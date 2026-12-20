/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.NumberTheory.PythagoreanTriples

/-!
# Constructing Pythagorean triples

For integers `m` and `n`, the triple with legs `m ^ 2 - n ^ 2` and
`2 * m * n` and hypotenuse entry `m ^ 2 + n ^ 2` satisfies the Pythagorean
equation. The module states the identity with all three entries scaled by
an arbitrary integer `k`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 1.6.
-/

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
