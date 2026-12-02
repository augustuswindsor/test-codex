"""Retrieve and authenticate the published data. Only data files are downloaded."""

import argparse
import gzip
from hashlib import sha256
from pathlib import Path
import subprocess
from urllib.request import Request, urlopen


COMMIT = '614c9a907bea6faea70a788498157c72b59d7300'
ROOT = f'https://raw.githubusercontent.com/vick33/open-math-agents/{COMMIT}/handoffs/oeis-a402276/gap-twenty'
FILES = {
    'W.txt': ('gap20-1017.txt', '57ab388dd715fbdc39292f081a05a29e0dcf3facca9bed24272179a0bb7db6c2'),
    'host33.txt': ('host33-20.txt', '488c041b99a6e1fbcf7b049c3dfba8620a56f863f11d3d1b93d611e79254ab0d'),
    'front33.txt.gz': ('front33-1018-d12-unique.txt.gz', '98321ba91d5cdb4b46a34a510e13c5f89ea747d16c264dfa2647bac854eee718'),
    'astra-residual-1022.tar.gz': ('refinement/astra-residual-1022.tar.gz', 'e030bd3b4f9105ed1348c933076352e64a7018d6989273c587910bcfc40f5b80'),
    'beauty-receipts-1430.tar.gz': ('refinement/beauty-receipts-1430.tar.gz', 'f436b58f6d2b39e6a714ad5d474637a1563060c361c48e86860e8e4298241c33'),
}
BLOBS = {
    'W.txt': '18da6627d766a4ad19e8d67c016d2fa8214bd1db',
    'host33.txt': '13fd88bc0e844a1be049df655f316e0e97c71bbb',
    'front33.txt.gz': 'f552819e67ad2b0751a9bc0074aa0b82467ea97e',
    'astra-residual-1022.tar.gz': 'a5d671d8f8b87e6b21ed9e086c13d9476daa8e31',
    'beauty-receipts-1430.tar.gz': 'b1732a68ad23e5e9ab46e8dc2b87112ded31fd23',
}
FRONTIER_SHA = 'fd87b9e088e31bb09863c8da3529c4b6d76b85994dc0ea5e14c60576b64ed09c'


def verify_hash(data, expected, name):
    if sha256(data).hexdigest() != expected:
        raise ValueError(f'SHA-256 mismatch for {name}')
    return data


def inputs(directory, download=False, git_directory=None):
    directory.mkdir(parents=True, exist_ok=True)
    data = {}
    for name, (remote, digest) in FILES.items():
        path = directory / name
        if path.exists():
            data[name] = verify_hash(path.read_bytes(), digest, name)
            continue
        if not download:
            raise FileNotFoundError(f'{path}; run prior_data.py to fetch the authenticated input files')
        if git_directory is not None:
            content = subprocess.check_output(['git', '-C', str(git_directory), 'cat-file', 'blob', BLOBS[name]])
        else:
            with urlopen(Request(f'{ROOT}/{remote}', headers={'User-Agent': 'A399821-geometry-verifier'}), timeout=45) as result:
                content = result.read(2_000_000)
        data[name] = verify_hash(content, digest, name)
        path.write_bytes(data[name])
        print(f'Fetched and verified {name}')
    data['front33.txt'] = verify_hash(gzip.decompress(data['front33.txt.gz']), FRONTIER_SHA, 'front33.txt')
    return data


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data', type=Path, default=Path('prior-data'))
    parser.add_argument('--git', type=Path, help='read the pinned blobs from a local Git clone instead of raw URLs')
    args = parser.parse_args()
    inputs(args.data, download=True, git_directory=args.git)
