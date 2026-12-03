"""Check a generated Lean certificate directly through AXLE and save its receipt."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


AXLE_CHECK = "https://api.axle.axiommath.ai/api/v1/check"
LEAN_ENVIRONMENT = "lean-4.33.1"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--timeout", type=int, default=300, help="AXLE worker timeout in seconds")
    args = parser.parse_args()
    if not 1 <= args.timeout <= 900:
        parser.error("--timeout must be between 1 and 900")
    data = args.source.read_bytes()
    source = args.source.read_text(encoding="utf-8-sig")
    request = Request(
        AXLE_CHECK,
        data=json.dumps(
            {"content": source, "environment": LEAN_ENVIRONMENT, "timeout_seconds": args.timeout}
        ).encode("utf-8"),
        headers={"Content-Type": "application/json"},
    )
    try:
        with urlopen(request, timeout=args.timeout + 30) as response:
            status, body = response.status, response.read()
    except HTTPError as error:
        status, body = error.code, error.read()
    except (OSError, URLError) as error:
        print(f"AXLE request failed: {error}", file=sys.stderr)
        return 1
    try:
        reply = json.loads(body)
    except ValueError:
        reply = {"error": body.decode("utf-8", errors="replace")}
    echoed_source = reply.get("content")
    matches = isinstance(echoed_source, str) and echoed_source.rstrip() == source.rstrip()
    args.receipt.write_text(
        json.dumps(
            {
                "http_status": status,
                "source_sha256": sha256(data).hexdigest(),
                "matches_source_ignoring_trailing_whitespace": matches,
                "reply": reply,
            },
            ensure_ascii=False,
            indent=2,
        ),
        encoding="utf-8",
    )
    messages = reply.get("lean_messages", {})
    info = reply.get("info", {})
    passed = (
        status == 200
        and reply.get("okay") is True
        and matches
        and not reply.get("failed_declarations")
        and not messages.get("errors")
    )
    print(f"{'PASS' if passed else 'FAIL'} | HTTP {status} | Source matches: {matches}")
    print(f"Lean: {info.get('environment')} | AXLE request: {info.get('request_id')}")
    for message in messages.get("infos", []) + messages.get("warnings", []) + messages.get("errors", []):
        print(message)
    if not passed and reply.get("error"):
        print(reply["error"], file=sys.stderr)
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
