/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liang Xiao, Haochen Ju, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Abel

/-!
# First-order Taylor expansion for polynomial composition

Over a field, the expansion of `P.comp (U + Q)` has constant term `P.comp U`,
linear term `(P.derivative.comp U) * Q`, and a remainder divisible by `Q ^ 2`.
The module also gives the expansion at `U = X` and the binomial specialization
for `(U + Q) ^ n`.

## References

* Mohamad Maassarani, [*On Some Local Rings*](https://arxiv.org/abs/2512.19197),
  Section 1.
-/

public section

namespace Polynomial

open scoped BigOperators

variable {𝕜 : Type*} [Field 𝕜]

/-- A first-order Taylor expansion of `P.comp` around an arbitrary center `U`. -/
lemma exists_comp_add_eq_taylor (P U Q : Polynomial 𝕜) :
    ∃ R : Polynomial 𝕜,
      P.comp (U + Q) = P.comp U + (P.derivative.comp U) * Q + R * Q ^ 2 := by
  obtain ⟨R, hR⟩ := exists_mul_sq_add_linear_part_eq_eval_add (P.map C) U Q
  rw [derivative_map, eval_map, eval_map, eval_map] at hR
  change R * Q ^ 2 + P.derivative.comp U * Q + P.comp U = P.comp (U + Q) at hR
  exact ⟨R, hR.symm.trans (by abel)⟩

/-- The first-order Taylor expansion at `X` of any polynomial over a field has a remainder divisible by `Q ^ 2` for a polynomial increment `Q`. -/
lemma exists_comp_X_add_eq_taylor
    (P : Polynomial 𝕜) (Q : Polynomial 𝕜) :
    ∃ R : Polynomial 𝕜,
      P.comp (Polynomial.X + Q) = P + P.derivative * Q + R * Q ^ 2 := by
  simpa only [comp_X] using exists_comp_add_eq_taylor P X Q

/-- Expand `(U + Q)^n` to first order in `Q`, with a remainder divisible by `Q^2`. -/
lemma exists_add_pow_eq_taylor (U Q : Polynomial 𝕜) (n : ℕ) :
    ∃ R : Polynomial 𝕜,
      (U + Q) ^ n = U ^ n + (n : Polynomial 𝕜) * U ^ (n - 1) * Q + R * Q ^ 2 := by
  simpa only [X_pow_comp, derivative_X_pow, mul_comp, C_comp, C_eq_natCast, natCast_comp] using
    exists_comp_add_eq_taylor (X ^ n) U Q

/-- Expand a monomial composed with `U + Q` to first order in `Q`. -/
private lemma exists_monomial_comp_add_eq_taylor (U Q : Polynomial 𝕜) (a : 𝕜) (n : ℕ) :
    ∃ R : Polynomial 𝕜,
      (monomial n a).comp (U + Q) =
        (monomial n a).comp U + ((monomial n a).derivative.comp U) * Q + R * Q ^ 2 := by
  exact exists_comp_add_eq_taylor (monomial n a) U Q

/-- The first-order expansion property is preserved under addition (for fixed `U` and `Q`). -/
private lemma exists_comp_add_taylor_add
    {U Q P₁ P₂ : Polynomial 𝕜}
    (h₁ :
      ∃ R, P₁.comp (U + Q) = P₁.comp U + (P₁.derivative.comp U) * Q + R * Q ^ 2)
    (h₂ :
      ∃ R, P₂.comp (U + Q) = P₂.comp U + (P₂.derivative.comp U) * Q + R * Q ^ 2) :
    ∃ R,
      (P₁ + P₂).comp (U + Q) =
        (P₁ + P₂).comp U + ((P₁ + P₂).derivative.comp U) * Q + R * Q ^ 2 := by
  obtain ⟨R₁, hR₁⟩ := h₁
  obtain ⟨R₂, hR₂⟩ := h₂
  refine ⟨R₁ + R₂, ?_⟩
  simp only [add_comp, derivative_add, add_mul, hR₁, hR₂]
  abel

/-- Expand `(X + Q)^n` to first order in `Q`, with a remainder divisible by `Q^2`. -/
private lemma exists_X_add_pow_eq_taylor (Q : Polynomial 𝕜) (n : ℕ) :
    ∃ R : Polynomial 𝕜,
      (X + Q) ^ n = X ^ n + (n : Polynomial 𝕜) * X ^ (n - 1) * Q + R * Q ^ 2 := by
  exact exists_add_pow_eq_taylor X Q n

/-- Expand a monomial composed with `X + Q` to first order in `Q`. -/
private lemma exists_monomial_comp_X_add_eq_taylor (Q : Polynomial 𝕜) (a : 𝕜) (n : ℕ) :
    ∃ R : Polynomial 𝕜,
      (monomial n a).comp (X + Q) = monomial n a + (monomial n a).derivative * Q + R * Q ^ 2 := by
  simpa only [comp_X] using exists_monomial_comp_add_eq_taylor X Q a n

/-- The first-order expansion property is preserved under addition (for fixed `Q`). -/
private lemma exists_comp_X_add_taylor_add
    {Q P₁ P₂ : Polynomial 𝕜}
    (h₁ : ∃ R, P₁.comp (X + Q) = P₁ + P₁.derivative * Q + R * Q ^ 2)
    (h₂ : ∃ R, P₂.comp (X + Q) = P₂ + P₂.derivative * Q + R * Q ^ 2) :
    ∃ R, (P₁ + P₂).comp (X + Q) = (P₁ + P₂) + (P₁ + P₂).derivative * Q + R * Q ^ 2 := by
  simpa only [comp_X] using
    exists_comp_add_taylor_add (U := X) (Q := Q) (P₁ := P₁) (P₂ := P₂) (by simpa only [comp_X] using h₁)
      (by simpa only [comp_X] using h₂)

end Polynomial
