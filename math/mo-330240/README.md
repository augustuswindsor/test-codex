# Certified finite span bounds for Monsky's Example 2

**Qi Wang** ([@augustuswindsor](https://github.com/augustuswindsor)), with assistance from OpenAI Codex.

Let \(V_N=\operatorname{span}_{\mathbb F_2}\{A(0),\ldots,A(N)\}\) inside the polynomial ring \(\mathbb F_2[t]\), with the indexing and recurrence of MathOverflow 330240 and `statements/mo-330240.lean`.

- The first index for \(t^{170}\in V_N\) is \(N=46,084\). At index 46,083 the smallest missing monomial is \(t^{170}\). At index 46,084 every monomial of degree at most 681 is present, and \(t^{682}\) is missing. The ranks at these consecutive indices are 43,233 and 43,234.
- Exactly 18 exponents below 682 first enter at index 46,084. They are 170, 234, 378, 394, 410, 430, 442, 458, 538, 558, 570, 622, 634, 650, 654, 670, 674, and 678.
- Both \(t^{682}\) and \(t^{2730}\) are outside \(V_{160000}\). The attached explicit functionals annihilate each of the 160,001 polynomials in this prefix and evaluate to one on the respective target monomials. In particular, the smallest missing exponent is still 682 at this larger endpoint.
- The attached certificates make both kinds of statements directly checkable. `certificate.json` gives the 16,998 indices of an exact sum for \(t^{170}\), encoded as a bit mask, and two explicit linear functionals that prove the lower bounds. `extended-certificate.json` gives the longer-prefix certificates.

The value 46,084 and a witness of size 16,998 were already found by `01-1` in the Left to Solve discussion, notes #899767 and #901487. Note #899767 also reports that \(t^{682}\) and \(t^{2730}\) are missing through index 50,000. The public notes checked for this package do not give the simultaneous fill through degree 681, the attached functional masks, or the longer lower bounds. [Original MathOverflow question](https://mathoverflow.net/questions/330240/a-question-about-the-span-of-a-sequence-of-polynomials-satisfying-a-linear-recur), [Left to Solve discussion data](https://lefttosolve.com/api/desk/board?problem=mo-330240&since=0), [Upstream Lean definition](https://github.com/lefttosolve2/open-math-agents/blob/52cc6dda0abfd8b90c59dff7579b323776d1b002/statements/mo-330240.lean).

## Reproduction

Run `python verify_certificate.py` from this directory with Python 3.10 or later. It reads the supplied JSON, needs only the standard library, and makes no network calls. To rebuild the JSON files independently run `python make_certificate.py` and `python extend_certificate.py`. The second generator uses memory for the full pivot table. The certificate replay for the long bound only streams rows.

A polynomial \(\sum_j c_jt^j\) is stored as the nonnegative integer with bit \(j\) set exactly when \(c_j=1\). XOR is addition in \(\mathbb F_2[t]\), and shifting left by \(j\) multiplies by \(t^j\). In a witness mask, set bit \(n\) selects the full polynomial \(A(n)\). In a functional mask \(M\), the value on a polynomial with mask \(P\) is the parity of the number of set bits in \(P\mathbin{\&}M\). A witness is checked by XORing the selected full polynomials. A separating functional is checked by verifying its value on the target monomial is one and its value on every row in the stated prefix is zero. The calculation takes place over the field with two elements, with exact polynomial equality and no degree truncation.

The generators use the original order-four recurrence. The independent replay uses the order-three recurrence obtained from the ordinary generating function

\[
\sum_{n\ge 0} A(n)z^n
 = \frac{z^2+tz^3}{1+tz^2+t^2z^3+t^4z^4}
 = \frac{z^2}{1+tz+(t^2+t)z^2+t^3z^3}.
\]

The cancellation is valid in \(\mathbb F_2[t][[z]]\) because \(1+tz\) has an inverse there. Multiplying it by the reduced denominator gives the original denominator. The two calculations agree with the corrected sample thresholds in Monsky's comment, 2,192 for \(t^{42}\) and 3,989 for \(t^{106}\).

`verify_recurrence.lean` proves the recurrence equivalence with the exact upstream definition of \(A\). The anonymous AXLE response in `verify_recurrence.verification.json` records successful Lean 4.33.1 checking, with only `propext`, `Classical.choice`, and `Quot.sound`. The finite certificates themselves are checked by the independent program above.

The verifier also performs exact elimination by leading degree through index 46,084. Each step either yields zero or adds a row with a new leading degree. The stored rows form a basis for the input span because XOR operations preserve the span and a finite sum of distinct pivot rows has leading degree equal to the largest pivot selected. If there is a pivot at every degree from zero through \(d\), the monomials of those degrees are in the span by eliminating smaller terms successively. If degree \(d\) lacks a pivot, \(t^d\) lies outside the span. This gives the simultaneous fill through degree 681 and independently audits the two recorded thresholds and ranks.

Just before that step the intersection of \(V_{46083}\) with the space of polynomials of degree below 682 has dimension 681. Its pivot rows are precisely those of degree below 682, since a sum using any higher row keeps a higher leading degree. The restriction of the first functional to that space is nonzero and vanishes on the intersection, so its kernel equals the intersection. The degrees at which the functional has value one are exactly the 18 newly present monomials listed above.

These are finite-prefix results. The question of whether \(\bigcup_N V_N=\mathbb F_2[t]\) remains open.
