module

public import Mathlib.NumberTheory.PythagoreanTriples

public section

namespace PythagoreanTriple

/-- For any integers `k`, `m`, and `n`, the standard quadratic parametrization,
scaled by `k`, satisfies the Pythagorean triple equation. -/
theorem parametrization (k m n : ℤ) :
    PythagoreanTriple (k * (m ^ 2 - n ^ 2)) (k * (2 * m * n)) (k * (m ^ 2 + n ^ 2)) := by
  delta PythagoreanTriple
  ring

end PythagoreanTriple

end
