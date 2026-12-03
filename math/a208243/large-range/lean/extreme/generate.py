"""Generate an axiom-auditable Lean proof of the least candidate at a fixed n."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from math import isqrt, prod
from pathlib import Path


HERE = Path(__file__).resolve().parent


def primes(limit):
    sieve = bytearray(b'\1') * (limit + 1)
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = b'\0' * ((limit-p*p) // p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def factorization(n, prime_list):
    factors = []
    for p in prime_list:
        if p*p > n:
            break
        e = 0
        while n % p == 0:
            e += 1
            n //= p
        if e:
            factors.append((p, e))
    if n > 1:
        factors.append((n, 1))
    return factors


def minimal_obstruction(divisors):
    covered = 0
    for d in divisors:
        if d > covered + 1:
            return covered + 1
        covered += d
    return None


def source_core():
    obstruction, core, subsum, prime = [
        (HERE / name).read_text(encoding='utf-8').rstrip()
        for name in ('PracticalCutoff.lean', 'Core.lean', 'DivisorSubsum.lean', 'Prime.lean')
    ]
    return [obstruction.rstrip(), '', 'set_option maxRecDepth 16000', 'set_option maxHeartbeats 0',
            '', core, '', subsum, '', prime, '']


def emit_primes(proof, requests, prime_list):
    seen = set()

    def bits(exp):
        return '[' + ', '.join('true' if c == '1' else 'false' for c in reversed(bin(exp)[2:])) + ']'

    def emit(p):
        if p in seen:
            return
        if any(p % d == 0 for d in prime_list if d <= isqrt(p)):
            raise ValueError(f'Positive witness requires a composite {p} to be prime')
        label = f'prime_{p}'
        if p < 1024:
            proof.extend([f'private theorem {label} : Nat.Prime {p} := by norm_num', ''])
            seen.add(p)
            return
        factors = factorization(p-1, prime_list)
        assert prod(q**e for q,e in factors) == p-1
        for q, _ in factors:
            emit(q)
        a = next(a for a in range(2,p) if pow(a,p-1,p) == 1
                 and all(pow(a,(p-1)//q,p) != 1 for q,_ in factors))
        expanded = [q for q,e in factors for _ in range(e)]
        product = str(expanded[-1])
        for q in reversed(expanded[:-1]):
            product = f'({q} * {product})'
        proof.extend([
            f'private theorem {label} : Nat.Prime {p} := by',
            f'  apply lucas_primality {p} (({a} : ℕ) : ZMod {p})',
            f'  · exact checked_pow (r := 1) {bits(p-1)} (by decide +kernel) (by decide +kernel)',
            '  · intro d hd hdiv',
            f'    rw [show ({p} : ℕ) - 1 = {product} by decide +kernel] at hdiv',
            '    simp only [hd.dvd_mul] at hdiv',
            ('    rcases hdiv with ' + ' | '.join('h' for _ in expanded)),
        ])
        for q in expanded:
            exp = (p-1)//q
            rem = pow(a,exp,p)
            proof.extend([
                f'    · have he : d = {q} := same_prime_dvd hd prime_{q} h',
                '      subst d',
                f'      exact checked_pow_ne_one (r := {rem}) {bits(exp)}',
                '        (by decide +kernel) (by decide +kernel) (by decide +kernel)',
            ])
        proof.append('')
        seen.add(p)

    for p in sorted(requests):
        emit(p)


def emit_sigma(proof, label, m, factors):
    multipliers = [f'({p}^{e})' for p, e in factors]
    total = prod(sum(p**i for i in range(e+1)) for p,e in factors)
    proof.extend([
        f'private theorem sigma_{label} : ArithmeticFunction.sigma 1 {m} = {total} := by',
        f'  rw [show ({m} : ℕ) = {" * ".join(multipliers)} by decide +kernel]',
    ])
    for i in reversed(range(1,len(multipliers))):
        left = ' * '.join(multipliers[:i])
        right = multipliers[i]
        proof.append('  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime '
                     f'(show ({left} : ℕ).gcd {right} = 1 by decide +kernel)]')
    for p,e in factors:
        proof.append(f'  rw [ArithmeticFunction.sigma_one_apply_prime_pow (i := {e}) prime_{p}]')
    proof.extend(['  decide +kernel', ''])


def joined(names):
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f'(covered_join {joined(names[:mid])} {joined(names[mid:])})'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('q', type=int)
    parser.add_argument('output', type=Path)
    parser.add_argument('--block', type=int, default=64)
    args = parser.parse_args()
    n, q, block = args.n, args.q, args.block
    if not 2 < q < 2*n-2 or not 1 <= block <= 128:
        parser.error('Require 2 < q < 2*n-2 and a block size from 1 through 128')
    total = 2*n-1
    p = total-q
    trial = primes(isqrt(total)+1)
    divisors = [[] for _ in range(q+3)]
    for d in range(1, q+3):
        for m in range(d, q+3, d):
            divisors[m].append(d)
    if minimal_obstruction(divisors[q]) or minimal_obstruction(divisors[q+2]):
        parser.error('the asserted q is not a practical pair')

    chosen = []
    categories = Counter()
    max_r = 0
    sum_r = 0

    def exclusion(x):
        nonlocal max_r, sum_r
        difference = total-x
        small = [(r, side) for side in range(2) if (r := minimal_obstruction(divisors[x+2*side]))]
        short_factor = next((d for d in trial[:12] if 1 < d < difference and difference % d == 0), None)
        if short_factor is not None:
            categories['factor'] += 1
            return 3*short_factor+2
        if small:
            r, side = min(small)
            max_r = max(max_r,r)
            sum_r += r
            categories['left' if side == 0 else 'right'] += 1
            return 3*r+side
        d = next((d for d in trial if 1 < d < difference and difference % d == 0), None)
        if d is None:
            raise ValueError(f'q={x} is already a valid smaller witness')
        categories['factor'] += 1
        return 3*d+2

    proof = source_core()
    facts = [factorization(q, trial), factorization(q+2, trial)]
    assert all(prod(a**e for a,e in f) == q+i*2 for i,f in enumerate(facts))
    emit_primes(proof, {p} | {a for f in facts for a,_ in f}, trial)
    for idx, m in enumerate([q,q+2]):
        emit_sigma(proof, str(idx), m, facts[idx])
    for r in (4, 6):
        codes = [exclusion(x) for x in range(r,q,12)]
        chosen.append((r,codes))
        names = []
        for a in range(0,len(codes),block):
            name = f'checked_{r}_{a}'
            names.append(name)
            part = codes[a:a+block]
            numbers = ',\n    '.join(', '.join(map(str,part[k:k+16])) for k in range(0,len(part),16))
            proof.extend([
                f'private theorem {name} : Covered {n} {r} {a} {a+len(part)} :=',
                f'  block_sound [{numbers}] {a} (by decide +kernel)',
                '',
            ])
        check = joined(names) if names else f'covered_empty {n} {r}'
        proof.extend([f'private theorem coverage_{r} : Covered {n} {r} 0 {len(codes)} := {check}', ''])
    d2 = exclusion(2)
    ds, ds2 = (', '.join(map(str,reversed(divisors[x]))) for x in [q,q+2])
    proof.extend([
        f'theorem witness_{n} : Represents {n} {q} := by',
        f'  refine ⟨coveringDivisors {q} (by decide) [{ds}] ?_ (by decide +kernel),',
        f'    coveringDivisors {q+2} (by decide) [{ds2}] ?_ (by decide +kernel), ?_⟩',
        '  · rw [← ArithmeticFunction.sigma_one_apply, sigma_0]; decide +kernel',
        '  · rw [← ArithmeticFunction.sigma_one_apply, sigma_1]; decide +kernel',
        f'  · exact prime_{p}', '',
        f'theorem minimal_{n} : ∀ q < {q}, ¬ Represents {n} q :=',
        f'  no_less coverage_4 coverage_6 (by decide) (by decide)',
        f'    (checkRow_sound (n := {n}) (q := 2) (code := {d2}) (by decide +kernel))', '',
        f'theorem least_{n} : IsLeast {{q : ℕ | Represents {n} q}} {q} := by',
        f'  refine ⟨witness_{n}, ?_⟩',
        f'  intro a ha',
        f'  exact le_of_not_gt (fun hlt => minimal_{n} a hlt ha)', '',
        'end A208243Least', '',
        f'#print axioms A208243Least.least_{n}', '',
    ])
    artifact = '\n'.join(proof).encode()
    args.output.write_bytes(artifact)
    data = {'n':n,'q':q,'prime':p,'block':block,'class_rows':{r:len(codes) for r,codes in chosen},
            'checks_by_kind':dict(categories),'max_obstruction':max_r,'sum_obstructions':sum_r,
            'sha256':sha256(artifact).hexdigest()}
    summary = data.copy()
    data.update({'positive_divisors':{q:divisors[q],q+2:divisors[q+2]},
                 'positive_factorizations':{q:facts[0],q+2:facts[1]},
                 'prime_minus_one_factors':factorization(p-1,trial),
                 'code_for_2':d2, 'codes':dict(chosen)})
    args.output.with_suffix('.certificate.json').write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(summary))


if __name__ == '__main__':
    main()
