"""Run both A208243 programs on the same consecutive intervals."""

import argparse
import subprocess
import sys
from pathlib import Path

from collect import combine, run, save
from verify import CHUNK, FIRST, LIMIT, Q_CAP, ranges, reproduced_tables


SCRIPTS = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("main_exe", type=Path)
    parser.add_argument("independent_exe", type=Path)
    parser.add_argument("output_directory", type=Path)
    parser.add_argument("--limit", type=int, default=LIMIT)
    parser.add_argument("--chunk", type=int, default=CHUNK)
    args = parser.parse_args()
    if min(args.limit, args.chunk) < FIRST:
        parser.error("limit and chunk must be at least 3")
    primary_exe = args.main_exe.resolve(strict=True)
    independent_exe = args.independent_exe.resolve(strict=True)
    output = args.output_directory.resolve()
    output.mkdir()
    primary = output / "main"
    independent = output / "independent"
    primary.mkdir()
    independent.mkdir()
    candidates = output / "candidates-100000.txt"
    subprocess.run([sys.executable, str(SCRIPTS / "practical_candidates.py"), str(Q_CAP), str(candidates)],
                   check=True)

    combined = []
    prefixes = []
    for lo, hi in ranges(args.limit, args.chunk):
        label = f"range-{lo}-{hi}"
        combined.append(run(primary_exe, lo, hi, Q_CAP, primary / f"{label}.tsv"))
        prefix = independent / label
        subprocess.run([str(independent_exe), str(candidates), str(hi), str(prefix), str(lo)], check=True)
        prefixes.append(str(prefix))
    save(combine(combined), primary / f"histogram-{args.limit}.tsv")
    subprocess.run([sys.executable, str(SCRIPTS / "audit_runs.py"), str(candidates),
                    str(independent / "combined"), *prefixes], check=True)
    reproduced_tables(output, args.limit, args.chunk)


if __name__ == "__main__":
    main()
