/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.ChowCohomology.ChernPolynomial.Newton
import ReasLib.AlgebraicGeometry.ChowCohomology.ChernPolynomial.Newton.Evaluation

open AlgebraicGeometry CategoryTheory

universe u

/- Example 42.43.6 (1): the integral Newton polynomial `Pₚ`. -/
@[stacks 0F9B] #check
  (AlgebraicGeometry.ChernPolynomial.Newton.polynomial : ℕ+ → MvPolynomial ℕ ℤ)

/- Example 42.43.6 (2): `Pₚ` is homogeneous for the grading `deg(cᵢ) = i`. -/

/- Example 42.43.6 (3): elementary-symmetric substitution evaluates `Pₚ` to a power sum. -/

/- Example 42.43.6 (4): homogeneity and universal evaluation uniquely characterize `Pₚ`. -/

/- Example 42.43.6 (5): the logarithmic generating-series characterization of `Pₚ`. -/

/- Example 42.43.6 (6): the integral Newton recurrence. -/

/- Example 42.43.6 (7): the formula `P₁ = c₁`. -/

/- Example 42.43.6 (8): the formula `P₂ = c₁² - 2c₂`. -/

/- Example 42.43.6 (9): the formula `P₃ = c₁³ - 3c₁c₂ + 3c₃`. -/

/- Example 42.43.6 (10): the formula `P₄ = c₁⁴ - 4c₁²c₂ + 4c₁c₃ + 2c₂² - 4c₄`. -/

/- Example 42.43.6 (11): intrinsic evaluation of `Pₚ` on a finite locally free module. -/

/- Example 42.43.6 (12): `P₀(E)` is the rank class. -/

