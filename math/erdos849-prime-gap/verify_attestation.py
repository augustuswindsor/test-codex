"""Check an OPN hosted verdict, its artifact hash and its Ed25519 service signature."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

SERVICE_KEY = "SHA256:bJR39nO37EkRaxo4CPqdhcHk+WL+sEnAJ9ujpkF7LXo"


def verify(record, proof_path, key_path):
    result = record["result"]
    att = result["attestation"]
    signature = att["signature"]
    if record["state"] != "done" or signature["kind"] != "service":
        raise ValueError("The record has no completed service attestation")
    digest = hashlib.sha256(proof_path.read_bytes()).hexdigest()
    if att["artifact_hash"] != digest or record["node_id"] != att["node_id"]:
        raise ValueError("The attestation names a different file or problem")
    if result["verdict"] != att["verdict"]:
        raise ValueError("The signed verdict and the job result differ")
    algorithm, public_key, *_ = key_path.read_text(encoding="utf8").split()
    fingerprint = "SHA256:" + base64.b64encode(hashlib.sha256(base64.b64decode(public_key)).digest()).decode().rstrip("=")
    if algorithm != "ssh-ed25519" or fingerprint != signature["key_id"] or fingerprint != SERVICE_KEY:
        raise ValueError("The public key is not the pinned service key")
    unsigned = {k:v for k,v in att.items() if k!="signature"}
    message = (json.dumps(unsigned, sort_keys=True, indent=2, ensure_ascii=False)+"\n").encode()
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        permitted=root/"allowed_signers"; sig=root/"attestation.sig"
        permitted.write_bytes(f"opn {algorithm} {public_key}\n".encode())
        sig.write_bytes((signature["value"].rstrip()+"\n").encode())
        subprocess.run(["ssh-keygen","-Y","verify","-f",str(permitted),"-I","opn",
                        "-n","opn-attestation","-s",str(sig)],input=message,check=True)
    print("Verified:",att["verdict"],"for",att["node_id"],"SHA-256",digest)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for name in ("record","proof","key"):
        ap.add_argument(name,type=Path)
    a=ap.parse_args()
    verify(json.loads(a.record.read_text(encoding="utf-8-sig")),a.proof,a.key)
