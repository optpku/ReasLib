/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ValidInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalizing valid lower inequalities

A valid lower inequality is nontrivial when it fails somewhere on the
nonnegative orthant. On a nonempty set closed under positive steps along
each coordinate, validity forces the coefficients to be nonnegative.
Nontriviality then forces the bound to be positive, so division by that
bound gives a valid unit lower bound with nonnegative coefficients.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.1.
-/

open scoped Matrix

public section

variable {n : ℕ}

/-- A lower inequality `δ ≤ γ ⬝ᵥ x` is nontrivial for `P` when it holds on `P` and fails
at some point of the nonnegative orthant. Negating the coefficients and bound converts the
validity condition on `P` into `is_valid_inequality P (-γ) (-δ)`. -/
@[expose] def IsNontrivialValidGeInequality
    (P : Set (Fin n → ℝ)) (γ : Fin n → ℝ) (δ : ℝ) : Prop :=
  (∀ ⦃x : Fin n → ℝ⦄, x ∈ P → δ ≤ γ ⬝ᵥ x) ∧
    ¬ ∀ x : Fin n → ℝ, (∀ j : Fin n, 0 ≤ x j) → δ ≤ γ ⬝ᵥ x

/-- `IsNontrivialValidGeInequality P γ δ` means validity of `δ ≤ γ ⬝ᵥ x` on `P` together with
failure of validity on the whole nonnegative orthant. -/
theorem isNontrivialValidGeInequality_iff
    {P : Set (Fin n → ℝ)} {γ : Fin n → ℝ} {δ : ℝ} :
    IsNontrivialValidGeInequality P γ δ ↔
      (∀ ⦃x : Fin n → ℝ⦄, x ∈ P → δ ≤ γ ⬝ᵥ x) ∧
        ¬ ∀ x : Fin n → ℝ, (∀ j : Fin n, 0 ≤ x j) → δ ≤ γ ⬝ᵥ x :=
  Iff.rfl

/-- Nontriviality of a lower inequality is equivalent to validity of the sign-reversed upper
inequality `(-γ) ⬝ᵥ x ≤ -δ` on `P` and failure of the original lower inequality on the whole
nonnegative orthant. -/
theorem isNontrivialValidGeInequality_iff_is_valid_inequality_neg
    {P : Set (Fin n → ℝ)} {γ : Fin n → ℝ} {δ : ℝ} :
    IsNontrivialValidGeInequality P γ δ ↔
      is_valid_inequality P (-γ) (-δ) ∧
        ¬ ∀ x : Fin n → ℝ, (∀ j : Fin n, 0 ≤ x j) → δ ≤ γ ⬝ᵥ x := by
  rw [isNontrivialValidGeInequality_iff, valid_ge_inequality_iff_is_valid_inequality_neg]

namespace IsNontrivialValidGeInequality

variable {P : Set (Fin n → ℝ)} {γ : Fin n → ℝ} {δ : ℝ}

/-- A nontrivial valid lower inequality is valid on the target set. -/
theorem valid
    (h : IsNontrivialValidGeInequality P γ δ) :
    ∀ ⦃x : Fin n → ℝ⦄, x ∈ P → δ ≤ γ ⬝ᵥ x :=
  h.1

/-- A nontrivial valid lower inequality does not already hold on the whole nonnegative orthant. -/
theorem not_validOnNonnegativeOrthant
    (h : IsNontrivialValidGeInequality P γ δ) :
    ¬ ∀ x : Fin n → ℝ, (∀ j : Fin n, 0 ≤ x j) → δ ≤ γ ⬝ᵥ x :=
  h.2

/-- Negating the coefficients and bound of a nontrivial valid lower inequality gives a valid
upper inequality on `P`. -/
theorem isValidInequalityNeg
    (h : IsNontrivialValidGeInequality P γ δ) :
    is_valid_inequality P (-γ) (-δ) :=
  valid_ge_inequality_iff_is_valid_inequality_neg.mp h.valid

end IsNontrivialValidGeInequality

/-- The candidate coefficients `γ'` for a normalized lower inequality have bound one on
`C` and are coordinatewise nonnegative. -/
@[expose] def IsNormalizedValidGeInequality
    (C : Set (Fin n → ℝ)) (γ : Fin n → ℝ) (δ : ℝ) (γ' : Fin n → ℝ) : Prop :=
  (∀ ⦃x : Fin n → ℝ⦄, x ∈ C → 1 ≤ γ' ⬝ᵥ x) ∧
    (∀ j : Fin n, 0 ≤ γ' j)

namespace IsNormalizedValidGeInequality

variable {C : Set (Fin n → ℝ)} {γ : Fin n → ℝ} {δ : ℝ} {γ' : Fin n → ℝ}

/-- A candidate is normalized if it gives a valid unit lower bound on `C` and has nonnegative
coefficients. -/
theorem mk
    (valid : ∀ ⦃x : Fin n → ℝ⦄, x ∈ C → 1 ≤ γ' ⬝ᵥ x)
    (coeff_nonneg : ∀ j : Fin n, 0 ≤ γ' j) :
    IsNormalizedValidGeInequality C γ δ γ' :=
  ⟨valid, coeff_nonneg⟩

/-- The dot product with the normalized coefficients is at least one at every point of `C`. -/
theorem valid (h : IsNormalizedValidGeInequality C γ δ γ') :
    ∀ ⦃x : Fin n → ℝ⦄, x ∈ C → 1 ≤ γ' ⬝ᵥ x :=
  h.1

/-- Every normalized coefficient is nonnegative. -/
theorem coeff_nonneg (h : IsNormalizedValidGeInequality C γ δ γ') :
    ∀ j : Fin n, 0 ≤ γ' j :=
  h.2

end IsNormalizedValidGeInequality

variable (C : Set (Fin n → ℝ))

/-- Validity on a nonempty set closed under nonnegative coordinate rays forces every coefficient
of a lower inequality to be nonnegative. -/
theorem valid_ge_inequality_coeff_nonneg_of_coordinate_rays
    (hC_coordinate_ray :
      ∀ j : Fin n, ∀ ⦃x : Fin n → ℝ⦄, x ∈ C → ∀ a : ℝ, 0 ≤ a →
        x + a • Pi.single j (1 : ℝ) ∈ C)
    (hC_nonempty : C.Nonempty)
    {γ : Fin n → ℝ}
    {δ : ℝ}
    (hvalid : ∀ ⦃x : Fin n → ℝ⦄, x ∈ C → δ ≤ γ ⬝ᵥ x) :
    ∀ j : Fin n, 0 ≤ γ j := by
  classical
  rcases hC_nonempty with ⟨x₀, hx₀⟩
  intro j
  by_contra hj
  have hj_neg : γ j < 0 := lt_of_not_ge hj
  have hj_ne : γ j ≠ 0 := ne_of_lt hj_neg
  let a := (γ ⬝ᵥ x₀ - δ + 1) / (-γ j)
  have ha : 0 ≤ a := by
    -- Validity at the anchor makes the numerator nonnegative, and the denominator is positive.
    have hnum_nonneg : 0 ≤ γ ⬝ᵥ x₀ - δ + 1 := by
      linarith [hvalid hx₀]
    have hden_nonneg : 0 ≤ -γ j := by
      linarith
    exact div_nonneg hnum_nonneg hden_nonneg
  have hshift_mem : x₀ + a • Pi.single j (1 : ℝ) ∈ C :=
    hC_coordinate_ray j hx₀ a ha
  have hshift_valid : δ ≤ γ ⬝ᵥ (x₀ + a • Pi.single j (1 : ℝ)) :=
    hvalid hshift_mem
  have hshift_value :
      γ ⬝ᵥ (x₀ + a • Pi.single j (1 : ℝ)) = δ - 1 := by
    -- The chosen distance along the negative coefficient ray lowers the value by exactly one.
    rw [dotProduct_add, dotProduct_smul, dotProduct_single_one]
    dsimp [a]
    field_simp [hj_ne]
    ring
  rw [hshift_value] at hshift_valid
  linarith

/-- A nontrivial valid lower inequality `δ ≤ γ ⬝ᵥ x` has positive bound `δ` on a nonempty
set of nonnegative vectors closed under nonnegative steps along every coordinate. -/
theorem IsNontrivialValidGeInequality.rhs_pos_of_coordinateRays
    (_hC_nonneg : ∀ ⦃x : Fin n → ℝ⦄, x ∈ C → ∀ j : Fin n, 0 ≤ x j)
    (hC_coordinate_ray :
      ∀ j : Fin n, ∀ ⦃x : Fin n → ℝ⦄, x ∈ C → ∀ a : ℝ, 0 ≤ a →
        x + a • Pi.single j (1 : ℝ) ∈ C)
    (hC_nonempty : C.Nonempty)
    (γ : Fin n → ℝ)
    (δ : ℝ)
    (hineq : IsNontrivialValidGeInequality C γ δ) :
    0 < δ := by
  have hγ_nonneg : ∀ j : Fin n, 0 ≤ γ j :=
    valid_ge_inequality_coeff_nonneg_of_coordinate_rays C hC_coordinate_ray hC_nonempty hineq.valid
  -- A nonpositive right-hand side would make the inequality valid on the whole orthant.
  by_contra hδ
  have hδ_nonpos : δ ≤ 0 := le_of_not_gt hδ
  apply hineq.not_validOnNonnegativeOrthant
  intro x hx_nonneg
  exact hδ_nonpos.trans (dotProduct_nonneg_of_nonneg hγ_nonneg hx_nonneg)

/-- On a nonempty set `C` of nonnegative vectors closed under nonnegative steps along every
coordinate, a nontrivial valid lower inequality `δ ≤ γ ⬝ᵥ x` rescales to the valid unit
lower bound `1 ≤ (δ⁻¹ • γ) ⬝ᵥ x`. -/
theorem IsNontrivialValidGeInequality.normalized_valid_of_coordinateRays
    (hC_nonneg : ∀ ⦃x : Fin n → ℝ⦄, x ∈ C → ∀ j : Fin n, 0 ≤ x j)
    (hC_coordinate_ray :
      ∀ j : Fin n, ∀ ⦃x : Fin n → ℝ⦄, x ∈ C → ∀ a : ℝ, 0 ≤ a →
        x + a • Pi.single j (1 : ℝ) ∈ C)
    (hC_nonempty : C.Nonempty)
    (γ : Fin n → ℝ)
    (δ : ℝ)
    (hineq : IsNontrivialValidGeInequality C γ δ) :
    ∀ ⦃x : Fin n → ℝ⦄, x ∈ C → 1 ≤ (δ⁻¹ • γ) ⬝ᵥ x := by
  have hδ_pos :=
    IsNontrivialValidGeInequality.rhs_pos_of_coordinateRays C hC_nonneg hC_coordinate_ray hC_nonempty γ δ hineq
  intro x hx
  -- Scale validity by the positive inverse of the right-hand side.
  have hscaled :=
    mul_le_mul_of_nonneg_left (hineq.valid hx) (inv_nonneg.mpr hδ_pos.le)
  simpa [smul_dotProduct, hδ_pos.ne'] using hscaled

/-- On a nonempty set of nonnegative vectors closed under nonnegative steps along every
coordinate, inverse-bound scaling of a nontrivial valid lower inequality yields a coefficient
vector `δ⁻¹ • γ` that is nonnegative in every coordinate. -/
theorem IsNontrivialValidGeInequality.normalized_coeff_nonneg_of_coordinateRays
    (hC_nonneg : ∀ ⦃x : Fin n → ℝ⦄, x ∈ C → ∀ j : Fin n, 0 ≤ x j)
    (hC_coordinate_ray :
      ∀ j : Fin n, ∀ ⦃x : Fin n → ℝ⦄, x ∈ C → ∀ a : ℝ, 0 ≤ a →
        x + a • Pi.single j (1 : ℝ) ∈ C)
    (hC_nonempty : C.Nonempty)
    (γ : Fin n → ℝ)
    (δ : ℝ)
    (hineq : IsNontrivialValidGeInequality C γ δ) :
    ∀ j : Fin n, 0 ≤ (δ⁻¹ • γ) j := by
  have hγ_nonneg : ∀ j : Fin n, 0 ≤ γ j :=
    valid_ge_inequality_coeff_nonneg_of_coordinate_rays C hC_coordinate_ray hC_nonempty hineq.valid
  have hδ_pos :=
    IsNontrivialValidGeInequality.rhs_pos_of_coordinateRays C hC_nonneg hC_coordinate_ray hC_nonempty γ δ hineq
  intro j
  -- Positive inverse scaling preserves coefficientwise nonnegativity.
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hδ_pos.le) (hγ_nonneg j)
