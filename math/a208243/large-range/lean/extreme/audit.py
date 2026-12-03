"""Independently audit the embedded integer obstruction certificate and AXLE receipt."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import re


def require(condition, message):
    if not condition:
        raise ValueError(message)


def divisor_list(m):
    small, large = [], []
    for d in range(1, isqrt(m)+1):
        if m % d == 0:
            small.append(d)
            if m // d != d:
                large.append(m // d)
    return small + list(reversed(large))


def practical(m):
    upper = 0
    for d in divisor_list(m):
        if d > upper + 1:
            return False
        upper += d
    return True


def audit(path, receipt):
    data = json.loads(path.with_suffix('.certificate.json').read_bytes())
    n, q, p = data['n'], data['q'], data['prime']
    raw = path.read_bytes()
    digest = sha256(raw).hexdigest()
    require(digest == data['sha256'], 'The Lean source has a different SHA-256')
    source = raw.decode('utf-8')
    require(p == 2*n-1-q and all(p % d for d in range(2,isqrt(p)+1)), 'The stated complement is not prime')
    require(practical(q) and practical(q+2), 'The stated pair fails the divisor gap test')
    if 'positive_divisors' in data:
        require(all(data['positive_divisors'][str(x)] == divisor_list(x) for x in (q, q+2)),
                'The displayed positive divisor lists differ from independent trial division')
    seen = set()
    kinds = Counter()
    source_codes = {}

    def audit_code(k, code):
        require(0 < k < q and k not in seen, f'Invalid or duplicated candidate {k}')
        seen.add(k)
        source_codes[k] = code
        witness, tag = divmod(code,3)
        if tag in (0,1):
            m = k + tag*2
            s = sum(d for d in divisor_list(m) if d <= witness)
            require(0 < m and witness <= m and s < witness, f'Invalid missing-sum proof for {k}')
            kinds['left' if tag == 0 else 'right'] += 1
        else:
            diff = 2*n-1-k
            require(1 < witness < diff and diff % witness == 0, f'Invalid composite divisor for {k}')
            kinds['factor'] += 1

    for r, start, numbers in re.findall(
            rf'^private theorem checked_(4|6)_(\d+) : Covered {n} \1 \2 \d+ :=\n'
            r'  block_sound \[([\d,\s]+)\]', source, re.M):
        r, start = int(r), int(start)
        for i, number in enumerate(numbers.split(',')):
            audit_code(12*(start+i)+r, int(number))
    d2 = re.search(rf'\(checkRow_sound \(n := {n}\) \(q := 2\) \(code := (\d+)\)',source)
    require(d2 is not None, 'Missing certificate for q = 2')
    audit_code(2, int(d2.group(1)))
    expected = {2} | {x for x in range(4,q) if x%12 in (4,6)}
    require(seen == expected and kinds == data['checks_by_kind'], 'The displayed integer certificate is incomplete')
    if 'codes' in data:
        cert_codes = {2:data['code_for_2']}
        for r, codes in data['codes'].items():
            cert_codes.update({12*k+int(r):code for k,code in enumerate(codes)})
        require(source_codes == cert_codes, 'The companion certificate codes do not match the Lean file')
    print(f'n={n}, least q={q}, prime={p}, verified {len(seen)} explicit obstruction rows')
    print(f'source SHA-256 {digest}')
    if receipt is None:
        return
    raw_receipt = receipt.read_bytes()
    check = json.loads(raw_receipt)
    reply = check['reply']
    messages = reply['lean_messages']
    require(check['http_status'] == 200 and reply['okay'] and not reply['failed_declarations']
            and not messages['errors'] and not messages['warnings'], 'AXLE did not return a clean result')
    require(check['matches_source_ignoring_trailing_whitespace']
            and check['source_sha256'] == digest and reply['content'].rstrip() == source.rstrip(),
            'AXLE checked a different source')
    theorem = f'A208243Least.least_{n}'
    expected_axioms = 'depends on axioms: [propext, Classical.choice, Quot.sound]'
    require(any(theorem in entry and expected_axioms in entry for entry in messages['infos']),
            'The expected axiom report is absent')
    print(f'Clean Lean kernel receipt {reply["info"]["request_id"]}, {reply["info"]["environment"]}')
    print(f'receipt SHA-256 {sha256(raw_receipt).hexdigest()}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('receipt', type=Path, nargs='?')
    options = parser.parse_args()
    audit(options.source, options.receipt)
