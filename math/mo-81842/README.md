# Exponential damping of a nonnegative integral

**Qi Wang (@augustuswindsor), with OpenAI Codex.** Given an occupation time a(x) between zero and t almost everywhere, and a nonnegative integrable weight w, the damped integral lies between exp(−t) times the undamped integral and the undamped integral itself. Assume the damped weight is integrable as in the registered statement.

The proof multiplies exp(−t) ≤ exp(−a(x)) ≤ 1 by w(x) and applies monotonicity of the integral on both sides. It formalizes the precise comparison selected by Genbox for the MathOverflow heat-equation question. The stochastic representation of the PDE is outside the theorem’s hypotheses. [Registered statement](https://lefttosolve.com/p/mo-81842) · [Original question](https://mathoverflow.net/questions/81842)

[Submission file](mo-81842.lean) · [Standalone theorem](ExactStatement.lean) · [Independent type and axiom verification](verification.json). The independent verifier compared the actual submitted proof body with the theorem type extracted from the official statement blob. The check passed in Lean 4.33.1.

## When equality holds

The lower bound is attained exactly when the damping time equals t almost everywhere that the weight is positive. The upper bound is attained exactly when the damping time is zero almost everywhere that the weight is positive. Zero-weight points can have any permitted damping time. Both statements follow by integrating a nonnegative difference and characterizing when its integral vanishes. [Formal theorem](EqualityCases.lean) · [Verification in Lean 4.33.1](equality-verification.json)
