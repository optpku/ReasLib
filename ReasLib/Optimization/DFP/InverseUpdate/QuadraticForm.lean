/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.InverseUpdate
public import ReasLib.LinearAlgebra.Matrix.PosDef.CauchySchwarz
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quadratic forms of inverse DFP updates

The inverse DFP update satisfies the secant equation when its two scalar
denominators are nonzero. For a real symmetric base matrix, its quadratic form
splits into the original form evaluated on a metric residual and a square
divided by the secant pairing. Starting from a positive-definite matrix with a
nonzero secant pairing, the updated matrix is positive definite exactly when
that pairing is positive.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5, for the symmetric update formula and the curvature criterion.
-/

public section

open scoped Matrix

universe u

namespace Matrix

/-- For a symmetric starting matrix the two factors of the first rank-one
correction are the same column vector. -/
theorem inverseDFPUpdate_eq_of_isSymm {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.IsSymm) (s y : ι → ℝ) :
    inverseDFPUpdate H s y = H + (s ⬝ᵥ y)⁻¹ • vecMulVec s s -
        (y ⬝ᵥ (H *ᵥ y))⁻¹ • vecMulVec (H *ᵥ y) (H *ᵥ y) := by
  have hy : y ᵥ* H = H *ᵥ y := by simpa [hH.eq] using Matrix.vecMul_transpose H y
  rw [inverseDFPUpdate_def, hy]
  abel

/-- The action of the inverse-form DFP update on a vector, expanded at one coordinate. -/
theorem inverseDFPUpdate_mulVec_apply {n : Type u} [Fintype n] (H : Matrix n n ℝ)
    (s y x : n → ℝ) (i : n) :
    (inverseDFPUpdate H s y *ᵥ x) i =
      (H *ᵥ x) i - (y ⬝ᵥ (H *ᵥ y))⁻¹ *
        ((H *ᵥ y) i * ((y ᵥ* H) ⬝ᵥ x)) +
        (s ⬝ᵥ y)⁻¹ * (s i * (s ⬝ᵥ x)) := by
  -- Expand the update action and evaluate each rank-one matrix on `x`.
  simp only [Matrix.inverseDFPUpdate_def, add_mulVec, sub_mulVec, smul_mulVec,
    vecMulVec_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    op_smul_eq_mul, smul_eq_mul]

/-- The quadratic form of an inverse-form DFP update, before using symmetry of the
base matrix. -/
theorem inverseDFPUpdate_dotProduct_mulVec {n : Type u} [Fintype n]
    (H : Matrix n n ℝ) (s y x : n → ℝ) :
    x ⬝ᵥ (inverseDFPUpdate H s y *ᵥ x) =
      x ⬝ᵥ (H *ᵥ x) - (y ⬝ᵥ (H *ᵥ y))⁻¹ *
        ((x ⬝ᵥ (H *ᵥ y)) * ((y ᵥ* H) ⬝ᵥ x)) +
        (s ⬝ᵥ y)⁻¹ * ((x ⬝ᵥ s) * (s ⬝ᵥ x)) := by
  -- Matrix and dot-product linearity separate the three quadratic contributions.
  simp only [Matrix.inverseDFPUpdate_def, add_mulVec, sub_mulVec, smul_mulVec,
    vecMulVec_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
    op_smul_eq_mul, smul_eq_mul]

/-- For a Hermitian real base matrix, the quadratic form of the inverse-form DFP
update is the usual difference and sum of two scalar squares. -/
theorem inverseDFPUpdate_dotProduct_mulVec_of_isHermitian {n : Type u} [Fintype n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (s y x : n → ℝ) :
    x ⬝ᵥ (inverseDFPUpdate H s y *ᵥ x) =
      x ⬝ᵥ (H *ᵥ x) - (y ⬝ᵥ (H *ᵥ y))⁻¹ * (x ⬝ᵥ (H *ᵥ y)) ^ 2 +
        (s ⬝ᵥ y)⁻¹ * (x ⬝ᵥ s) ^ 2 := by
  -- Hermitian symmetry identifies the row factor with `H *ᵥ y`.
  have hyH : y ᵥ* H = H *ᵥ y := by
    have hstar := Matrix.star_mulVec H y
    rw [hH.eq] at hstar
    simpa using hstar.symm
  -- Substitute the row identity and commute the remaining real dot products.
  rw [inverseDFPUpdate_dotProduct_mulVec, hyH,
    dotProduct_comm (H *ᵥ y) x, dotProduct_comm s x]
  ring

/-- If both update denominators are nonzero, the inverse-form DFP update sends
the secant vector `y` to the displacement vector `s`. -/
theorem inverseDFPUpdate_mulVec_secant {n : Type u} [Fintype n]
    {H : Matrix n n ℝ} {s y : n → ℝ} (hHy : y ⬝ᵥ (H *ᵥ y) ≠ 0)
    (hsy : s ⬝ᵥ y ≠ 0) :
    inverseDFPUpdate H s y *ᵥ y = s := by
  -- Check the secant equation coordinatewise using the expanded update action.
  funext i
  rw [inverseDFPUpdate_mulVec_apply, ← dotProduct_mulVec]
  field_simp [hHy, hsy]
  ring

/-- For a positive definite starting matrix and nonzero secant pairing, the
inverse DFP update is positive definite exactly when the secant curvature is positive. -/
theorem PosDef.inverseDFPUpdate_iff {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.PosDef) {s y : ι → ℝ} (hsy : s ⬝ᵥ y ≠ 0) :
    (Matrix.inverseDFPUpdate H s y).PosDef ↔ 0 < s ⬝ᵥ y := by
  constructor
  · intro hpos
    have hy : y ≠ 0 := by rintro rfl; exact hsy (by simp)
    have hHy : 0 < y ⬝ᵥ (H *ᵥ y) := by simpa using hH.dotProduct_mulVec_pos hy
    have h : 0 < y ⬝ᵥ (Matrix.inverseDFPUpdate H s y *ᵥ y) := by simpa using hpos.dotProduct_mulVec_pos hy
    rw [Matrix.inverseDFPUpdate_mulVec_secant (ne_of_gt hHy) hsy, dotProduct_comm] at h
    exact h
  · exact hH.inverseDFPUpdate

/-- An inverse-form DFP update of a Hermitian real matrix is Hermitian. -/
theorem inverseDFPUpdate_isHermitian {n : Type u} [Fintype n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (s y : n → ℝ) :
    (inverseDFPUpdate H s y).IsHermitian := by
  -- Symmetry turns the metric correction into a scaled self outer product.
  have hyH : y ᵥ* H = H *ᵥ y := by
    have hstar := Matrix.star_mulVec H y
    rw [hH.eq] at hstar
    simpa using hstar.symm
  have hmetricOuter : (vecMulVec (H *ᵥ y) (y ᵥ* H)).IsHermitian := by
    rw [hyH]
    simp [Matrix.IsHermitian]
  have hsecantOuter : (vecMulVec s s).IsHermitian := by
    simp [Matrix.IsHermitian]
  -- Hermitian matrices are closed under real scaling, subtraction, and addition.
  rw [Matrix.inverseDFPUpdate_def]
  exact (hH.sub (hmetricOuter.smul (IsSelfAdjoint.all _))).add
    (hsecantOuter.smul (IsSelfAdjoint.all _))

/-- For a Hermitian real base matrix and nonzero secant and metric pairings,
the inverse DFP quadratic form splits into the base quadratic form of the
metric residual and the secant square divided by the secant pairing. -/
theorem inverseDFPUpdate_quadraticForm_eq_completedSquare
    {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (s y x : ι → ℝ)
    (hsy : dotProduct s y ≠ 0) (hyHy : dotProduct y (H.mulVec y) ≠ 0) :
    let α := dotProduct x (H.mulVec y) / dotProduct y (H.mulVec y)
    dotProduct x ((inverseDFPUpdate H s y).mulVec x) =
      dotProduct (x - α • y) (H.mulVec (x - α • y)) +
        (dotProduct s x)^2 / dotProduct s y := by
  have hxy : dotProduct y (H.mulVec x) = dotProduct x (H.mulVec y) := by
    simpa only [(Matrix.isHermitian_iff_isSymm.mp hH).eq] using
      Matrix.dotProduct_transpose_mulVec H y x
  dsimp
  rw [inverseDFPUpdate_dotProduct_mulVec_of_isHermitian hH,
    Matrix.mulVec_sub, Matrix.mulVec_smul]
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, hxy,
    dotProduct_comm x s]
  ring_nf
  field_simp [hsy, hyHy]
  ring

namespace PosDef

/-- Positive definiteness and positive secant curvature make both scalar
denominators of the inverse-form DFP update positive. -/
theorem inverseDFPUpdate_denominators_pos {n : Type u} [Fintype n]
    {H : Matrix n n ℝ} {s y : n → ℝ} (hH : H.PosDef) (hsy : 0 < s ⬝ᵥ y) :
    0 < y ⬝ᵥ (H *ᵥ y) ∧ 0 < s ⬝ᵥ y := by
  exact ⟨hH.inverseDFPUpdate_denominator_pos hsy, hsy⟩

/-- Removing the rank-one component in the `H *ᵥ y` direction leaves a
nonnegative quadratic form. -/
theorem inverseDFPUpdate_projectedQuadratic_nonneg {n : Type u} [Fintype n]
    {H : Matrix n n ℝ} (hH : H.PosDef) {y : n → ℝ} (hy : y ≠ 0) (x : n → ℝ) :
    0 ≤ x ⬝ᵥ (H *ᵥ x) -
      (y ⬝ᵥ (H *ᵥ y))⁻¹ * (x ⬝ᵥ (H *ᵥ y)) ^ 2 := by
  apply sub_nonneg.mpr
  apply (inv_mul_le_iff₀ (by simpa using hH.dotProduct_mulVec_pos hy)).2
  simpa only [mul_comm] using hH.dotProduct_mulVec_sq_le x y

/-- An inverse-form DFP update of a real positive-definite matrix with positive
secant curvature has a strictly positive quadratic form on every nonzero vector. -/
theorem inverseDFPUpdate_dotProduct_mulVec_pos {n : Type u} [Fintype n]
    {H : Matrix n n ℝ} {s y x : n → ℝ} (hH : H.PosDef)
    (hsy : 0 < s ⬝ᵥ y) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (Matrix.inverseDFPUpdate H s y *ᵥ x) := by
  simpa using (hH.inverseDFPUpdate hsy).dotProduct_mulVec_pos hx

end PosDef

end Matrix
