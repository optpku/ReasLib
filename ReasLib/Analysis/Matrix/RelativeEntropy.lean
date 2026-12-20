/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import ReasLib.Analysis.Matrix.FunctionalCalculus
public import ReasLib.Analysis.Matrix.InversePerspective
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative entropy of real matrices

A vectorized left/right multiplication pencil gives the weighted integral representation
of trace relative entropy and yields joint convexity and Klein’s inequality.
-/

public section

open scoped BigOperators Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory NormedSpace Filter

noncomputable section

namespace Matrix

section LeftRightDenominator

variable {n : Type*} [Fintype n] [DecidableEq n]

/--
The Kronecker matrix for the left/right multiplication operator
`X ↦ A * X + t • (X * B)` under `Matrix.vec`.

Mathlib vectorizes matrices columnwise, so right multiplication by `B` is represented by
`Bᵀ ⊗ₖ I`, while left multiplication by `A` is represented by `I ⊗ₖ A`.
-/
@[expose] def leftRightDenominatorMatrix
    (A B : Matrix n n ℝ) (t : ℝ) : Matrix (n × n) (n × n) ℝ :=
  (1 : Matrix n n ℝ) ⊗ₖ A + t • (Bᵀ ⊗ₖ (1 : Matrix n n ℝ))

omit [Fintype n] in
/-- For diagonal inputs, the left/right denominator is diagonal on vectorized indices. -/
theorem leftRightDenominatorMatrix_diagonal
    (d e : n → ℝ) (t : ℝ) :
    leftRightDenominatorMatrix (diagonal d) (diagonal e) t =
      diagonal (fun ij : n × n => d ij.2 + t * e ij.1) := by
  ext ij kl
  rcases ij with ⟨i, j⟩
  rcases kl with ⟨k, l⟩
  simp [leftRightDenominatorMatrix, Matrix.kroneckerMap_apply]
  by_cases h₁ : i = k
  · subst k
    by_cases h₂ : j = l
    · subst l
      simp
    · simp [h₂]
  · simp [h₁]

/--
The inverse of the diagonal left/right denominator, in the `Ring.inverse` form used by
`Matrix.inv_diagonal`. Under pointwise nonzero hypotheses this specializes to scalar reciprocals.
-/
theorem leftRightDenominatorMatrix_diagonal_inv
    (d e : n → ℝ) (t : ℝ) :
    (leftRightDenominatorMatrix (diagonal d) (diagonal e) t)⁻¹ =
      diagonal (Ring.inverse fun ij : n × n => d ij.2 + t * e ij.1) := by
  rw [leftRightDenominatorMatrix_diagonal, Matrix.inv_diagonal]

/--
The left/right denominator is positive definite when `A` and `B` are positive definite and
`t ≥ 0`.
-/
theorem leftRightDenominatorMatrix_posDef
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (leftRightDenominatorMatrix A B t).PosDef := by
  have hleft : ((1 : Matrix n n ℝ) ⊗ₖ A).PosDef :=
    Matrix.PosDef.one.kronecker hA
  have hright : (Bᵀ ⊗ₖ (1 : Matrix n n ℝ)).PosSemidef :=
    hB.transpose.posSemidef.kronecker Matrix.PosDef.one.posSemidef
  exact hleft.add_posSemidef (hright.smul ht)

/-- The vectorized pencil acts by left multiplication by `A` plus `t` times right
multiplication by `B`. -/
theorem leftRightDenominatorMatrix_mulVec_vec
    (A B X : Matrix n n ℝ) (t : ℝ) :
    leftRightDenominatorMatrix A B t *ᵥ vec X =
      vec (A * X + t • (X * B)) := by
  unfold leftRightDenominatorMatrix
  rw [add_mulVec, smul_mulVec]
  rw [← Matrix.vec_mul_eq_mulVec A X, Matrix.kronecker_mulVec_vec]
  simp [transpose_transpose]

/-- Simultaneous unitary conjugation intertwines the actions of the original and conjugated
pencils. -/
theorem leftRightDenominatorMatrix_conjStarAlgAut_mulVec_vec
    (U : unitaryGroup n ℝ) (A B X : Matrix n n ℝ) (t : ℝ) :
    leftRightDenominatorMatrix
        (Unitary.conjStarAlgAut ℝ _ U A) (Unitary.conjStarAlgAut ℝ _ U B) t *ᵥ
      vec (Unitary.conjStarAlgAut ℝ _ U X) =
        vec (Unitary.conjStarAlgAut ℝ _ U (A * X + t • (X * B))) := by
  rw [leftRightDenominatorMatrix_mulVec_vec]
  apply congr_arg Matrix.vec
  calc
    Unitary.conjStarAlgAut ℝ _ U A * Unitary.conjStarAlgAut ℝ _ U X +
          t • (Unitary.conjStarAlgAut ℝ _ U X * Unitary.conjStarAlgAut ℝ _ U B)
        = Unitary.conjStarAlgAut ℝ _ U (A * X) +
          t • Unitary.conjStarAlgAut ℝ _ U (X * B) := by
      have hcancel : ∀ Y : Matrix n n ℝ,
          star (U : Matrix n n ℝ) * ((U : Matrix n n ℝ) * Y) = Y := by
        intro Y
        rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
      simp [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, hcancel]
    _ = Unitary.conjStarAlgAut ℝ _ U (A * X + t • (X * B)) := by
      rw [map_add, map_smul]

/-- The pencil acts by the diagonal coordinate weights after a common unitary change of basis. -/
theorem leftRightDenominatorMatrix_conjStarAlgAut_diagonal_mulVec_vec
    (U : unitaryGroup n ℝ) (d e : n → ℝ) (X : Matrix n n ℝ) (t : ℝ) :
    leftRightDenominatorMatrix
        (Unitary.conjStarAlgAut ℝ _ U (diagonal d))
        (Unitary.conjStarAlgAut ℝ _ U (diagonal e)) t *ᵥ
      vec (Unitary.conjStarAlgAut ℝ _ U X) =
        vec (Unitary.conjStarAlgAut ℝ _ U
          (diagonal d * X + t • (X * diagonal e))) := by
  exact leftRightDenominatorMatrix_conjStarAlgAut_mulVec_vec U (diagonal d) (diagonal e) X t

/-- Independent unitary changes of left and right basis intertwine the two pencil actions. -/
theorem leftRightDenominatorMatrix_twoSidedUnitary_mulVec_vec
    (U V : unitaryGroup n ℝ) (A B X : Matrix n n ℝ) (t : ℝ) :
    leftRightDenominatorMatrix
        (Unitary.conjStarAlgAut ℝ _ U A) (Unitary.conjStarAlgAut ℝ _ V B) t *ᵥ
      vec ((U : Matrix n n ℝ) * X * star (V : Matrix n n ℝ)) =
        vec ((U : Matrix n n ℝ) * (A * X + t • (X * B)) * star (V : Matrix n n ℝ)) := by
  rw [leftRightDenominatorMatrix_mulVec_vec]
  apply congr_arg Matrix.vec
  calc
    Unitary.conjStarAlgAut ℝ _ U A *
          ((U : Matrix n n ℝ) * X * star (V : Matrix n n ℝ)) +
        t • (((U : Matrix n n ℝ) * X * star (V : Matrix n n ℝ)) *
          Unitary.conjStarAlgAut ℝ _ V B)
        = (U : Matrix n n ℝ) * (A * X) * star (V : Matrix n n ℝ) +
          t • ((U : Matrix n n ℝ) * (X * B) * star (V : Matrix n n ℝ)) := by
      have hcancelU : ∀ Y : Matrix n n ℝ,
          star (U : Matrix n n ℝ) * ((U : Matrix n n ℝ) * Y) = Y := by
        intro Y
        rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
      have hcancelV : ∀ Y : Matrix n n ℝ,
          star (V : Matrix n n ℝ) * ((V : Matrix n n ℝ) * Y) = Y := by
        intro Y
        rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
      simp [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, hcancelU, hcancelV]
    _ = (U : Matrix n n ℝ) * (A * X + t • (X * B)) * star (V : Matrix n n ℝ) := by
      rw [Matrix.mul_add, Matrix.add_mul]
      simp [Matrix.mul_assoc]

/-- The diagonal pencil equation is solved by dividing each coordinate by its nonzero pencil
weight in the two unitary bases. -/
theorem leftRightDenominatorMatrix_twoSidedUnitary_diagonal_solve_mulVec_vec
    (U V : unitaryGroup n ℝ) {d e : n → ℝ}
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    {t : ℝ} (ht : 0 ≤ t) (Y : Matrix n n ℝ) :
    let W : Matrix n n ℝ := Matrix.of fun i j => Y i j / (d i + t * e j)
    leftRightDenominatorMatrix
        (Unitary.conjStarAlgAut ℝ _ U (diagonal d))
        (Unitary.conjStarAlgAut ℝ _ V (diagonal e)) t *ᵥ
      vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ)) =
        vec ((U : Matrix n n ℝ) * Y * star (V : Matrix n n ℝ)) := by
  intro W
  rw [leftRightDenominatorMatrix_twoSidedUnitary_mulVec_vec]
  apply congr_arg Matrix.vec
  congr 2
  ext i j
  have hden : d i + t * e j ≠ 0 := by
    exact ne_of_gt (add_pos_of_pos_of_nonneg (hd i) (mul_nonneg ht (le_of_lt (he j))))
  simp [W, Matrix.diagonal_mul, Matrix.mul_diagonal, div_eq_mul_inv]
  calc
    d i * (Y i j * (d i + t * e j)⁻¹) +
        t * (Y i j * (d i + t * e j)⁻¹ * e j) =
      (d i + t * e j) * (Y i j * (d i + t * e j)⁻¹) := by
        ring
    _ = Y i j := by
      field_simp [hden]

/-- Positive-definite inputs and a nonnegative parameter give a coordinate solution in their
two Hermitian eigenbases. -/
theorem leftRightDenominatorMatrix_posDef_spectral_solve_mulVec_vec
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : 0 ≤ t) :
    let U := hA.isHermitian.eigenvectorUnitary
    let V := hB.isHermitian.eigenvectorUnitary
    let d := hA.isHermitian.eigenvalues
    let e := hB.isHermitian.eigenvalues
    let Y : Matrix n n ℝ := star (U : Matrix n n ℝ) * (A - B) * (V : Matrix n n ℝ)
    let W : Matrix n n ℝ := Matrix.of fun i j => Y i j / (d i + t * e j)
    leftRightDenominatorMatrix A B t *ᵥ
      vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ)) =
        vec (A - B) := by
  intro U V d e Y W
  have hspecA : A = Unitary.conjStarAlgAut ℝ _ U (diagonal d) := by
    simpa [U, d] using hA.isHermitian.spectral_theorem
  have hspecB : B = Unitary.conjStarAlgAut ℝ _ V (diagonal e) := by
    simpa [V, e] using hB.isHermitian.spectral_theorem
  calc
    leftRightDenominatorMatrix A B t *ᵥ
        vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ)) =
      leftRightDenominatorMatrix
          (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U (diagonal d))
          (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) V (diagonal e)) t *ᵥ
        vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ)) := by
          rw [hspecA, hspecB]
    _ =
          vec ((U : Matrix n n ℝ) * Y * star (V : Matrix n n ℝ)) := by
      exact leftRightDenominatorMatrix_twoSidedUnitary_diagonal_solve_mulVec_vec
        U V (fun i => by simpa [d, U] using hA.eigenvalues_pos i)
          (fun i => by simpa [e, V] using hB.eigenvalues_pos i) ht Y
    _ = vec (A - B) := by
      apply congr_arg Matrix.vec
      rw [show Y = star (U : Matrix n n ℝ) * (A - B) * (V : Matrix n n ℝ) from rfl]
      rw [Matrix.mul_assoc (star (U : Matrix n n ℝ)) (A - B) (V : Matrix n n ℝ)]
      rw [← Matrix.mul_assoc (U : Matrix n n ℝ) (star (U : Matrix n n ℝ))
        ((A - B) * (V : Matrix n n ℝ))]
      rw [show (U : Matrix n n ℝ) * star (U : Matrix n n ℝ) = 1 from
        Unitary.coe_mul_star_self U]
      simp [Matrix.mul_assoc]

/-- For positive-definite inputs and a nonnegative parameter, applying the inverse pencil
gives the spectral coordinate solution. -/
theorem leftRightDenominatorMatrix_posDef_inv_mulVec_spectral_solve
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : 0 ≤ t) :
    let U := hA.isHermitian.eigenvectorUnitary
    let V := hB.isHermitian.eigenvectorUnitary
    let d := hA.isHermitian.eigenvalues
    let e := hB.isHermitian.eigenvalues
    let Y : Matrix n n ℝ := star (U : Matrix n n ℝ) * (A - B) * (V : Matrix n n ℝ)
    let W : Matrix n n ℝ := Matrix.of fun i j => Y i j / (d i + t * e j)
    (leftRightDenominatorMatrix A B t)⁻¹ *ᵥ vec (A - B) =
      vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ)) := by
  intro U V d e Y W
  let D : Matrix (n × n) (n × n) ℝ := leftRightDenominatorMatrix A B t
  let z : n × n → ℝ := vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ))
  have hsolve : D *ᵥ z = vec (A - B) := by
    simpa [D, z, U, V, d, e, Y, W] using
      leftRightDenominatorMatrix_posDef_spectral_solve_mulVec_vec hA hB ht
  have hD_pos : D.PosDef := by
    simpa [D] using leftRightDenominatorMatrix_posDef hA hB ht
  have hdet : IsUnit D.det := by
    exact (ne_of_gt hD_pos.det_pos).isUnit
  calc
    D⁻¹ *ᵥ vec (A - B) = D⁻¹ *ᵥ (D *ᵥ z) := by
      rw [hsolve]
    _ = (D⁻¹ * D) *ᵥ z := by
      rw [Matrix.mulVec_mulVec]
    _ = z := by
      rw [Matrix.nonsing_inv_mul D hdet, Matrix.one_mulVec]

omit [Fintype n] in
/-- The pencil at a linear combination of pairs is the same linear combination of their pencils. -/
theorem leftRightDenominatorMatrix_affine
    (A₁ A₂ B₁ B₂ : Matrix n n ℝ) (t a b : ℝ) :
    leftRightDenominatorMatrix (a • A₁ + b • A₂) (a • B₁ + b • B₂) t =
      a • leftRightDenominatorMatrix A₁ B₁ t +
        b • leftRightDenominatorMatrix A₂ B₂ t := by
  ext ij kl
  simp [leftRightDenominatorMatrix, Matrix.kroneckerMap_apply]
  ring

/-- The trace of the sandwich by the one-row matrix of a vector is the corresponding quadratic
form. -/
theorem trace_rowMatrixOfVec_mul_mul_conjTranspose
    {ι : Type*} [Fintype ι] (v : ι → ℝ) (M : Matrix ι ι ℝ) :
    trace (replicateRow Unit v * M * (replicateRow Unit v)ᴴ) =
      v ⬝ᵥ (M *ᵥ v) := by
  simp [replicateRow_apply, trace, Matrix.diag, Matrix.mul_apply, dotProduct,
    Matrix.mulVec, Finset.univ_unique, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- The adjoint of a two-sided unitary action for the vectorized dot product uses the adjoint
changes of basis. -/
theorem vec_dotProduct_twoSidedUnitary
    (U V : unitaryGroup n ℝ) (X W : Matrix n n ℝ) :
    vec X ⬝ᵥ vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ)) =
      vec (star (U : Matrix n n ℝ) * X * (V : Matrix n n ℝ)) ⬝ᵥ vec W := by
  rw [Matrix.vec_dotProduct_vec, Matrix.vec_dotProduct_vec]
  simp only [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_transpose, transpose_mul]
  rw [show (Xᵀ * ((U : Matrix n n ℝ) * W * (V : Matrix n n ℝ)ᵀ)).trace =
      ((V : Matrix n n ℝ)ᵀ * (Xᵀ * ((U : Matrix n n ℝ) * W))).trace by
    rw [show Xᵀ * ((U : Matrix n n ℝ) * W * (V : Matrix n n ℝ)ᵀ) =
        (Xᵀ * ((U : Matrix n n ℝ) * W)) * (V : Matrix n n ℝ)ᵀ by
      simp [Matrix.mul_assoc]]
    rw [trace_mul_comm]]
  simp [Matrix.mul_assoc]

/-- The squared entries in each row of a real unitary matrix sum to one. -/
theorem unitaryGroup_sum_sq_row (U : unitaryGroup n ℝ) (i : n) :
    ∑ j, ((U : Matrix n n ℝ) i j) ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix n n ℝ => M i i) (Unitary.coe_mul_star_self U)
  simpa [Matrix.mul_apply, dotProduct, pow_two, star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- The squared entries in each column of a real unitary matrix sum to one. -/
theorem unitaryGroup_sum_sq_col (U : unitaryGroup n ℝ) (j : n) :
    ∑ i, ((U : Matrix n n ℝ) i j) ^ 2 = 1 := by
  have h := congrArg (fun M : Matrix n n ℝ => M j j) (Unitary.coe_star_mul_self U)
  simpa [Matrix.mul_apply, dotProduct, pow_two, star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- The diagonal of a real diagonal sandwich is the sum of its diagonal weights times squared
column entries. -/
theorem conjTranspose_diagonal_mul_self_diag
    (C : Matrix n n ℝ) (d : n → ℝ) (j : n) :
    (star C * diagonal d * C) j j = ∑ i, d i * (C i j) ^ 2 := by
  simp [Matrix.mul_apply, Matrix.diagonal, pow_two, star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  refine Finset.sum_congr rfl ?_
  intro i hi
  ring

/--
The operator-level integrand in the noncommutative relative-entropy representation, written as an
inverse perspective after vectorizing the left/right multiplication operator.
-/
@[expose] def leftRightRelativeEntropyIntegrand
    (t : ℝ) (A B : Matrix n n ℝ) : ℝ :=
  trace (replicateRow Unit (vec (A - B)) *
    (leftRightDenominatorMatrix A B t)⁻¹ *
      (replicateRow Unit (vec (A - B)))ᴴ)

/-- The trace-sandwich integrand is the quadratic form of the inverse pencil on the vectorized
difference. -/
theorem leftRightRelativeEntropyIntegrand_eq_quadratic
    (t : ℝ) (A B : Matrix n n ℝ) :
    leftRightRelativeEntropyIntegrand t A B =
      vec (A - B) ⬝ᵥ ((leftRightDenominatorMatrix A B t)⁻¹ *ᵥ vec (A - B)) := by
  rw [leftRightRelativeEntropyIntegrand, trace_rowMatrixOfVec_mul_mul_conjTranspose]

/-- For positive-definite matrices and a nonnegative parameter, the integrand is a weighted
sum of squared difference entries in the two eigenbases. -/
theorem leftRightRelativeEntropyIntegrand_posDef_spectral
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : 0 ≤ t) :
    let U := hA.isHermitian.eigenvectorUnitary
    let V := hB.isHermitian.eigenvectorUnitary
    let d := hA.isHermitian.eigenvalues
    let e := hB.isHermitian.eigenvalues
    let Y : Matrix n n ℝ := star (U : Matrix n n ℝ) * (A - B) * (V : Matrix n n ℝ)
    leftRightRelativeEntropyIntegrand t A B =
      ∑ i, ∑ j, (Y i j) ^ 2 / (d i + t * e j) := by
  intro U V d e Y
  let W : Matrix n n ℝ := Matrix.of fun i j => Y i j / (d i + t * e j)
  rw [leftRightRelativeEntropyIntegrand_eq_quadratic]
  rw [leftRightDenominatorMatrix_posDef_inv_mulVec_spectral_solve hA hB ht]
  change vec (A - B) ⬝ᵥ vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ)) =
    ∑ i, ∑ j, (Y i j) ^ 2 / (d i + t * e j)
  rw [vec_dotProduct_twoSidedUnitary U V (A - B) W]
  have hY : star (U : Matrix n n ℝ) * (A - B) * (V : Matrix n n ℝ) = Y := rfl
  rw [hY]
  simp [dotProduct, Matrix.vec, W, pow_two, div_eq_mul_inv, Fintype.sum_prod_type, mul_assoc]
  rw [Finset.sum_comm]

/-- In the two eigenbases, each difference entry is the eigenvalue difference times the
corresponding eigenvector overlap. -/
theorem posDef_spectral_difference_twoSided_entries
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    let U := hA.isHermitian.eigenvectorUnitary
    let V := hB.isHermitian.eigenvectorUnitary
    let d := hA.isHermitian.eigenvalues
    let e := hB.isHermitian.eigenvalues
    let C : Matrix n n ℝ := star (U : Matrix n n ℝ) * (V : Matrix n n ℝ)
    ∀ i j,
      (star (U : Matrix n n ℝ) * (A - B) * (V : Matrix n n ℝ)) i j =
        (d i - e j) * C i j := by
  intro U V d e C i j
  have hspecA : A = Unitary.conjStarAlgAut ℝ _ U (diagonal d) := by
    simpa [U, d] using hA.isHermitian.spectral_theorem
  have hspecB : B = Unitary.conjStarAlgAut ℝ _ V (diagonal e) := by
    simpa [V, e] using hB.isHermitian.spectral_theorem
  have hC : C = star (U : Matrix n n ℝ) * (V : Matrix n n ℝ) := rfl
  have hcancelU : ∀ Y : Matrix n n ℝ,
      star (U : Matrix n n ℝ) * ((U : Matrix n n ℝ) * Y) = Y := by
    intro Y
    rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  have hleft :
      star (U : Matrix n n ℝ) * A * (V : Matrix n n ℝ) = diagonal d * C := by
    rw [hspecA]
    simp [hC, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, hcancelU]
  have hright :
      star (U : Matrix n n ℝ) * B * (V : Matrix n n ℝ) = C * diagonal e := by
    rw [hspecB]
    simp [hC, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
  calc
    (star (U : Matrix n n ℝ) * (A - B) * (V : Matrix n n ℝ)) i j =
        (star (U : Matrix n n ℝ) * A * (V : Matrix n n ℝ) -
          star (U : Matrix n n ℝ) * B * (V : Matrix n n ℝ)) i j := by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = (diagonal d * C - C * diagonal e) i j := by
      rw [hleft, hright]
    _ = (d i - e j) * C i j := by
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring

/-- The diagonal entries of the first matrix in the second matrix’s eigenbasis are averages of
its eigenvalues weighted by squared overlaps. -/
theorem posDef_spectral_conj_diag_entries
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    let U := hA.isHermitian.eigenvectorUnitary
    let V := hB.isHermitian.eigenvectorUnitary
    let d := hA.isHermitian.eigenvalues
    let C : Matrix n n ℝ := star (U : Matrix n n ℝ) * (V : Matrix n n ℝ)
    ∀ j,
      (star (V : Matrix n n ℝ) * A * (V : Matrix n n ℝ)) j j =
        ∑ i, d i * (C i j) ^ 2 := by
  intro U V d C j
  have hspecA : A = Unitary.conjStarAlgAut ℝ _ U (diagonal d) := by
    simpa [U, d] using hA.isHermitian.spectral_theorem
  have hC : C = star (U : Matrix n n ℝ) * (V : Matrix n n ℝ) := rfl
  have hconj :
      star (V : Matrix n n ℝ) * A * (V : Matrix n n ℝ) =
        star C * diagonal d * C := by
    rw [hspecA]
    simp [hC, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc,
      star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hconj]
  exact conjTranspose_diagonal_mul_self_diag C d j

/-- For positive-definite inputs and a nonnegative parameter, the integrand is a sum of
eigenvalue perspective terms weighted by squared overlaps. -/
theorem leftRightRelativeEntropyIntegrand_posDef_spectral_overlap
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : 0 ≤ t) :
    let U := hA.isHermitian.eigenvectorUnitary
    let V := hB.isHermitian.eigenvectorUnitary
    let d := hA.isHermitian.eigenvalues
    let e := hB.isHermitian.eigenvalues
    let C : Matrix n n ℝ := star (U : Matrix n n ℝ) * (V : Matrix n n ℝ)
    leftRightRelativeEntropyIntegrand t A B =
      ∑ i, ∑ j, (C i j) ^ 2 * ((d i - e j) ^ 2 / (d i + t * e j)) := by
  intro U V d e C
  rw [leftRightRelativeEntropyIntegrand_posDef_spectral hA hB ht]
  change
    ∑ i, ∑ j,
        ((star (U : Matrix n n ℝ) * (A - B) * (V : Matrix n n ℝ)) i j) ^ 2 /
            (d i + t * e j) =
      ∑ i, ∑ j, (C i j) ^ 2 * ((d i - e j) ^ 2 / (d i + t * e j))
  have hentry :
      ∀ i j,
        (star (U : Matrix n n ℝ) * (A - B) * (V : Matrix n n ℝ)) i j =
          (d i - e j) * C i j := by
    simpa [U, V, d, e, C] using posDef_spectral_difference_twoSided_entries hA hB
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [hentry i j]
  ring

/--
Joint convexity of the operator-level relative-entropy integrand represented by the inverse of
`X ↦ A * X + t • (X * B)`.
-/
theorem leftRightRelativeEntropyIntegrand_jointConvex
    {A₁ A₂ B₁ B₂ : Matrix n n ℝ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {t : ℝ} (ht : 0 ≤ t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    leftRightRelativeEntropyIntegrand t
        (a • A₁ + b • A₂) (a • B₁ + b • B₂) ≤
      a * leftRightRelativeEntropyIntegrand t A₁ B₁ +
        b * leftRightRelativeEntropyIntegrand t A₂ B₂ := by
  let N₁ : Matrix Unit (n × n) ℝ := replicateRow Unit (vec (A₁ - B₁))
  let N₂ : Matrix Unit (n × n) ℝ := replicateRow Unit (vec (A₂ - B₂))
  let D₁ : Matrix (n × n) (n × n) ℝ := leftRightDenominatorMatrix A₁ B₁ t
  let D₂ : Matrix (n × n) (n × n) ℝ := leftRightDenominatorMatrix A₂ B₂ t
  have hD₁ : D₁.PosDef := by
    simpa [D₁] using leftRightDenominatorMatrix_posDef hA₁ hB₁ ht
  have hD₂ : D₂.PosDef := by
    simpa [D₂] using leftRightDenominatorMatrix_posDef hA₂ hB₂ ht
  have hpersp :=
    trace_inversePerspective_jointConvex (m := Unit) (k := n × n)
      (X := (1 : Matrix Unit Unit ℝ)) Matrix.PosDef.one.posSemidef
      (B₁ := N₁) (B₂ := N₂) (D₁ := D₁) (D₂ := D₂)
      hD₁ hD₂ ha hb hab
  change
      trace ((1 : Matrix Unit Unit ℝ) *
        ((a • N₁ + b • N₂) * (a • D₁ + b • D₂)⁻¹ * (a • N₁ + b • N₂)ᴴ)) ≤
      a * trace ((1 : Matrix Unit Unit ℝ) * (N₁ * D₁⁻¹ * N₁ᴴ)) +
        b * trace ((1 : Matrix Unit Unit ℝ) * (N₂ * D₂⁻¹ * N₂ᴴ)) at hpersp
  have hnum :
      a • N₁ + b • N₂ =
        replicateRow Unit
          (vec ((a • A₁ + b • A₂) - (a • B₁ + b • B₂))) := by
    ext u ij
    cases u
    change
      a * ((A₁ - B₁) ij.2 ij.1) + b * ((A₂ - B₂) ij.2 ij.1) =
        ((a • A₁ + b • A₂) - (a • B₁ + b • B₂)) ij.2 ij.1
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
    ring
  have hden :
      a • D₁ + b • D₂ =
        leftRightDenominatorMatrix
          (a • A₁ + b • A₂) (a • B₁ + b • B₂) t := by
    simpa [D₁, D₂] using
      (leftRightDenominatorMatrix_affine A₁ A₂ B₁ B₂ t a b).symm
  rw [hnum, hden] at hpersp
  simpa [leftRightRelativeEntropyIntegrand, N₁, N₂, D₁, D₂,
    Matrix.mul_assoc] using hpersp

/-- Nonnegativity of the operator-level left/right relative-entropy integrand. -/
theorem leftRightRelativeEntropyIntegrand_nonneg
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ leftRightRelativeEntropyIntegrand t A B := by
  let N : Matrix Unit (n × n) ℝ := replicateRow Unit (vec (A - B))
  let D : Matrix (n × n) (n × n) ℝ := leftRightDenominatorMatrix A B t
  have hD : D.PosDef := by
    simpa [D] using leftRightDenominatorMatrix_posDef hA hB ht
  have hpsd : (N * D⁻¹ * Nᴴ).PosSemidef :=
    hD.inv.posSemidef.mul_mul_conjTranspose_same N
  simpa [leftRightRelativeEntropyIntegrand, N, D] using hpsd.trace_nonneg

end LeftRightDenominator

section ScalarRelativeEntropyRepresentation

/--
Scalar improper-integral representation for the perspective of `x log x`.

This is the one-dimensional identity behind the noncommutative left/right representation with
denominator `A + tB`; the corresponding representation measure has density `t / (1 + t)^2` on
`(0, ∞)`.
-/
theorem real_log_perspective_integral {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi (0 : ℝ), ((x - 1) ^ 2 * t) / ((x + t) * (1 + t) ^ 2) =
      x * Real.log x - x + 1 := by
  let F : ℝ → ℝ :=
    ((fun t : ℝ => -x * Real.log (x + t)) + fun t => x * Real.log (1 + t)) +
      fun t => (x - 1) * (1 + t)⁻¹
  let f : ℝ → ℝ :=
    fun t => ((x - 1) ^ 2 * t) / ((x + t) * (1 + t) ^ 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (f t) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have hxt_pos : 0 < x + t := by linarith
    have h1t_pos : 0 < 1 + t := by linarith
    have hxt : x + t ≠ 0 := hxt_pos.ne'
    have h1t : 1 + t ≠ 0 := h1t_pos.ne'
    have hlogx : HasDerivAt (fun y : ℝ => Real.log (x + y)) (1 / (x + t)) t := by
      have hbase : HasDerivAt (fun y : ℝ => x + y) 1 t :=
        (hasDerivAt_id t).const_add x
      simpa [one_div] using hbase.log hxt
    have hlog1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + t)) t := by
      have hbase : HasDerivAt (fun y : ℝ => 1 + y) 1 t :=
        (hasDerivAt_id t).const_add 1
      simpa [one_div] using hbase.log h1t
    have hinv1 : HasDerivAt (fun y : ℝ => (x - 1) * (1 + y)⁻¹)
        ((x - 1) * (-1 / (1 + t) ^ 2)) t := by
      have hbase : HasDerivAt (fun y : ℝ => 1 + y) 1 t :=
        (hasDerivAt_id t).const_add 1
      simpa using (hbase.inv h1t).const_mul (x - 1)
    have hraw : HasDerivAt F
        ((-x) * (1 / (x + t)) + x * (1 / (1 + t)) +
          ((x - 1) * (-1 / (1 + t) ^ 2))) t := by
      simpa [F] using ((hlogx.const_mul (-x)).add (hlog1.const_mul x)).add hinv1
    convert hraw using 1
    change
      ((x - 1) ^ 2 * t) / ((x + t) * (1 + t) ^ 2) =
        -x * (1 / (x + t)) + x * (1 / (1 + t)) +
          (x - 1) * (-1 / (1 + t) ^ 2)
    field_simp [hxt, h1t]
    ring
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ f t := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hden_pos : 0 < (x + t) * (1 + t) ^ 2 := by positivity
    exact div_nonneg (mul_nonneg (sq_nonneg _) ht0) hden_pos.le
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hlog_ratio :
        Tendsto (fun t : ℝ => Real.log ((1 + t) / (x + t))) atTop (𝓝 0) := by
      have hratio :
          Tendsto (fun t : ℝ => (1 + t) / (x + t)) atTop (𝓝 1) := by
        have hden_atTop : Tendsto (fun t : ℝ => x + t) atTop atTop :=
          tendsto_atTop_add_const_left atTop x tendsto_id
        have hsmall :
            Tendsto (fun t : ℝ => (1 - x) / (x + t)) atTop (𝓝 0) := by
          have hinv : Tendsto (fun t : ℝ => (x + t)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp hden_atTop
          simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hinv :
            Tendsto (fun t : ℝ => (1 - x) * (x + t)⁻¹) atTop (𝓝 ((1 - x) * 0)))
        have hsum : Tendsto (fun t : ℝ => 1 + (1 - x) / (x + t)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add hsmall
        refine hsum.congr' ?_
        filter_upwards [Ioi_mem_atTop (-x)] with t ht
        have ht' : -x < t := ht
        have hxt : x + t ≠ 0 := by linarith
        field_simp [hxt]
        ring
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
    have hmain :
        Tendsto (fun t : ℝ => x * Real.log ((1 + t) / (x + t))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hlog_ratio
    have htail : Tendsto (fun t : ℝ => (x - 1) * (1 + t)⁻¹) atTop (𝓝 0) := by
      have hden : Tendsto (fun t : ℝ => (1 + t)) atTop atTop :=
        tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
      have hinv : Tendsto (fun t : ℝ => (1 + t)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hden
      simpa using (tendsto_const_nhds.mul hinv :
        Tendsto (fun t : ℝ => (x - 1) * (1 + t)⁻¹) atTop (𝓝 ((x - 1) * 0)))
    have hF_eq :
        (fun t => F t) =ᶠ[atTop]
          fun t => x * Real.log ((1 + t) / (x + t)) + (x - 1) * (1 + t)⁻¹ := by
      filter_upwards [Ioi_mem_atTop (max 0 (-x))] with t ht
      have hxt_pos : 0 < x + t := by
        have ht' : -x < t := lt_of_le_of_lt (le_max_right 0 (-x)) ht
        linarith
      have h1t_pos : 0 < 1 + t := by
        have ht0 : 0 < t := lt_of_le_of_lt (le_max_left 0 (-x)) ht
        linarith
      simp [F]
      rw [Real.log_div h1t_pos.ne' hxt_pos.ne']
      ring
    simpa using (hmain.add htail).congr' hF_eq.symm
  have hInt := integral_Ioi_of_hasDerivAt_of_nonneg'
      (a := (0 : ℝ)) (g := F) (g' := f) (l := 0) hderiv hnonneg hlim
  calc
    ∫ t in Set.Ioi (0 : ℝ), ((x - 1) ^ 2 * t) / ((x + t) * (1 + t) ^ 2)
        = ∫ t in Set.Ioi (0 : ℝ), f t := rfl
    _ = 0 - F 0 := hInt
    _ = x * Real.log x - x + 1 := by
      simp [F, Real.log_one]
      ring

/--
Two-parameter scalar relative-entropy representation with denominator `a + t b`.

This is the scalar specialization of the left/right representation target:
`a * (log a - log b)` is the affine term `a - b` plus the perspective integral.
-/
theorem real_relativeEntropy_integral_representation
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ),
        ((a - b) ^ 2 * t) / ((a + t * b) * (1 + t) ^ 2) =
      a * (Real.log a - Real.log b) - (a - b) := by
  have hx : 0 < a / b := div_pos ha hb
  have hpoint :
      Set.EqOn
        (fun t : ℝ => ((a - b) ^ 2 * t) / ((a + t * b) * (1 + t) ^ 2))
        (fun t : ℝ => b * ((((a / b) - 1) ^ 2 * t) / (((a / b) + t) * (1 + t) ^ 2)))
        (Set.Ioi (0 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hbne : b ≠ 0 := hb.ne'
    have hden₁ : a + t * b ≠ 0 := by positivity
    have hden₂ : a / b + t ≠ 0 := by
      have : 0 < a / b + t := by positivity
      exact this.ne'
    have hden₃ : 1 + t ≠ 0 := by positivity
    field_simp [hbne, hden₁, hden₂, hden₃]
  calc
    ∫ t in Set.Ioi (0 : ℝ), ((a - b) ^ 2 * t) / ((a + t * b) * (1 + t) ^ 2)
        = ∫ t in Set.Ioi (0 : ℝ),
            b * ((((a / b) - 1) ^ 2 * t) / (((a / b) + t) * (1 + t) ^ 2)) := by
      exact setIntegral_congr_fun measurableSet_Ioi hpoint
    _ = b * (∫ t in Set.Ioi (0 : ℝ),
            (((a / b) - 1) ^ 2 * t) / (((a / b) + t) * (1 + t) ^ 2)) := by
      rw [integral_const_mul]
    _ = b * ((a / b) * Real.log (a / b) - (a / b) + 1) := by
      rw [real_log_perspective_integral hx]
    _ = a * (Real.log a - Real.log b) - (a - b) := by
      rw [Real.log_div ha.ne' hb.ne']
      field_simp [hb.ne']
      ring

/-- Density form of `real_relativeEntropy_integral_representation`. -/
theorem real_relativeEntropy_integral_representation_density
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ),
        (t / (1 + t) ^ 2) * ((a - b) ^ 2 / (a + t * b)) =
      a * (Real.log a - Real.log b) - (a - b) := by
  calc
    ∫ t in Set.Ioi (0 : ℝ),
        (t / (1 + t) ^ 2) * ((a - b) ^ 2 / (a + t * b))
        = ∫ t in Set.Ioi (0 : ℝ),
            ((a - b) ^ 2 * t) / ((a + t * b) * (1 + t) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro t ht
      have hden₁ : a + t * b ≠ 0 := by
        exact (add_pos_of_pos_of_nonneg ha (mul_nonneg (le_of_lt ht) hb.le)).ne'
      have hden₂ : (1 + t) ^ 2 ≠ 0 := by
        have ht0 : 0 < t := ht
        have h1t : 1 + t ≠ 0 := by linarith
        exact pow_ne_zero 2 h1t
      field_simp [hden₁, hden₂]
    _ = a * (Real.log a - Real.log b) - (a - b) :=
      real_relativeEntropy_integral_representation ha hb

/-- Integrability of the scalar relative-entropy representation integrand on `(0, ∞)`. -/
theorem real_relativeEntropy_integrand_integrableOn
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn
      (fun t : ℝ => ((a - b) ^ 2 * t) / ((a + t * b) * (1 + t) ^ 2))
      (Set.Ioi (0 : ℝ)) := by
  by_cases hab : a = b
  · subst a
    simp
  · rw [IntegrableOn]
    refine Integrable.of_integral_ne_zero ?_
    have hrepr := real_relativeEntropy_integral_representation (a := a) (b := b) ha hb
    have hx : 0 < a / b := div_pos ha hb
    have hxne : a / b ≠ 1 := by
      intro h
      have hbne : b ≠ 0 := hb.ne'
      have : a = b := by
        field_simp [hbne] at h
        exact h
      exact hab this
    have hinner_pos : 0 < (a / b) * Real.log (a / b) - (a / b) + 1 := by
      have hlt := Real.self_sub_one_lt_mul_log hx.le hxne
      linarith
    have hrhs_pos : 0 < a * (Real.log a - Real.log b) - (a - b) := by
      have hrewrite :
          a * (Real.log a - Real.log b) - (a - b) =
            b * ((a / b) * Real.log (a / b) - (a / b) + 1) := by
        rw [Real.log_div ha.ne' hb.ne']
        have hbne : b ≠ 0 := hb.ne'
        field_simp [hbne]
        ring
      rw [hrewrite]
      exact mul_pos hb hinner_pos
    exact ne_of_gt (by simpa [hrepr] using hrhs_pos)

end ScalarRelativeEntropyRepresentation

section DiagonalLeftRightIntegralRepresentation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The integrand for positive-definite inputs multiplied by the weight `t / (1 + t)^2` is
integrable on the positive half-line. -/
theorem integrableOn_leftRightRelativeEntropyIntegrand_posDef_density
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    IntegrableOn
      (fun t : ℝ => (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B)
      (Set.Ioi (0 : ℝ)) := by
  let U := hA.isHermitian.eigenvectorUnitary
  let V := hB.isHermitian.eigenvectorUnitary
  let d := hA.isHermitian.eigenvalues
  let e := hB.isHermitian.eigenvalues
  let C : Matrix n n ℝ := star (U : Matrix n n ℝ) * (V : Matrix n n ℝ)
  let f : n → n → ℝ → ℝ :=
    fun i j t => (C i j) ^ 2 *
      (((d i - e j) ^ 2 * t) / ((d i + t * e j) * (1 + t) ^ 2))
  have hd : ∀ i, 0 < d i := by
    intro i
    simpa [d, U] using hA.eigenvalues_pos i
  have he : ∀ j, 0 < e j := by
    intro j
    simpa [e, V] using hB.eigenvalues_pos j
  have hf :
      IntegrableOn (fun t : ℝ => ∑ i, ∑ j, f i j t) (Set.Ioi (0 : ℝ)) := by
    rw [IntegrableOn]
    exact integrable_finsetSum Finset.univ fun i hi =>
      integrable_finsetSum Finset.univ fun j hj =>
        (real_relativeEntropy_integrand_integrableOn
          (a := d i) (b := e j) (hd i) (he j)).const_mul ((C i j) ^ 2)
  refine hf.congr_fun ?_ measurableSet_Ioi
  intro t ht
  change (∑ i, ∑ j, f i j t) =
    (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B
  have hoverlap :
      leftRightRelativeEntropyIntegrand t A B =
        ∑ i, ∑ j, (C i j) ^ 2 * ((d i - e j) ^ 2 / (d i + t * e j)) := by
    simpa [U, V, d, e, C] using
      leftRightRelativeEntropyIntegrand_posDef_spectral_overlap hA hB (le_of_lt ht)
  rw [hoverlap]
  simp only [f]
  rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl ?_).symm
  intro i hi
  rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl ?_).symm
  intro j hj
  have hden₁ : d i + t * e j ≠ 0 := by
    exact (add_pos_of_pos_of_nonneg (hd i) (mul_nonneg (le_of_lt ht) (le_of_lt (he j)))).ne'
  have hden₂ : (1 + t) ^ 2 ≠ 0 := by
    have h1t_pos : 0 < 1 + t := by linarith [show 0 < t from ht]
    have h1t : 1 + t ≠ 0 := h1t_pos.ne'
    exact pow_ne_zero 2 h1t
  field_simp [hden₁, hden₂]

/--
For positive-definite matrices, the weighted relative-entropy integral is the sum
of scalar relative entropies of the eigenvalue pairs weighted by the squared overlaps
of the corresponding eigenvectors.
-/
theorem LeftRightRelativeEntropy.integral_eq_spectral_overlap
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    let U := hA.isHermitian.eigenvectorUnitary
    let V := hB.isHermitian.eigenvectorUnitary
    let d := hA.isHermitian.eigenvalues
    let e := hB.isHermitian.eigenvalues
    let C : Matrix n n ℝ := star (U : Matrix n n ℝ) * (V : Matrix n n ℝ)
    ∫ t in Set.Ioi (0 : ℝ),
        (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B =
      ∑ i, ∑ j,
        (C i j) ^ 2 * (d i * (Real.log (d i) - Real.log (e j)) - (d i - e j)) := by
  intro U V d e C
  let f : n → n → ℝ → ℝ :=
    fun i j t => (C i j) ^ 2 *
      (((d i - e j) ^ 2 * t) / ((d i + t * e j) * (1 + t) ^ 2))
  have hd : ∀ i, 0 < d i := by
    intro i
    simpa [d, U] using hA.eigenvalues_pos i
  have he : ∀ j, 0 < e j := by
    intro j
    simpa [e, V] using hB.eigenvalues_pos j
  calc
    ∫ t in Set.Ioi (0 : ℝ),
        (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B =
      ∫ t in Set.Ioi (0 : ℝ), ∑ i, ∑ j, f i j t := by
        refine setIntegral_congr_fun measurableSet_Ioi ?_
        intro t ht
        change (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B =
          ∑ i, ∑ j, f i j t
        have hoverlap :
            leftRightRelativeEntropyIntegrand t A B =
              ∑ i, ∑ j, (C i j) ^ 2 * ((d i - e j) ^ 2 / (d i + t * e j)) := by
          simpa [U, V, d, e, C] using
            leftRightRelativeEntropyIntegrand_posDef_spectral_overlap hA hB (le_of_lt ht)
        rw [hoverlap]
        simp only [f]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hden₁ : d i + t * e j ≠ 0 := by
          exact (add_pos_of_pos_of_nonneg (hd i) (mul_nonneg (le_of_lt ht) (le_of_lt (he j)))).ne'
        have hden₂ : (1 + t) ^ 2 ≠ 0 := by
          have h1t_pos : 0 < 1 + t := by linarith [show 0 < t from ht]
          have h1t : 1 + t ≠ 0 := h1t_pos.ne'
          exact pow_ne_zero 2 h1t
        field_simp [hden₁, hden₂]
    _ = ∑ i, ∫ t in Set.Ioi (0 : ℝ), ∑ j, f i j t := by
      rw [integral_finsetSum]
      intro i hi
      exact integrable_finsetSum Finset.univ fun j hj =>
        (real_relativeEntropy_integrand_integrableOn
          (a := d i) (b := e j) (hd i) (he j)).const_mul ((C i j) ^ 2)
    _ = ∑ i, ∑ j, ∫ t in Set.Ioi (0 : ℝ), f i j t := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [integral_finsetSum]
      intro j hj
      exact (real_relativeEntropy_integrand_integrableOn
        (a := d i) (b := e j) (hd i) (he j)).const_mul ((C i j) ^ 2)
    _ = ∑ i, ∑ j,
        (C i j) ^ 2 * (d i * (Real.log (d i) - Real.log (e j)) - (d i - e j)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp [f, integral_const_mul,
        real_relativeEntropy_integral_representation (a := d i) (b := e j) (hd i) (he j)]

end DiagonalLeftRightIntegralRepresentation

section RelativeEntropyIntegrand

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix relative entropy in trace form, `tr(A(log A - log B))`. -/
@[expose] def traceMatrixRelativeEntropy (A B : Matrix n n ℝ) : ℝ :=
  trace (A * (CFC.log A - CFC.log B))

/-- The self-entropy trace term `tr(A log A)` as a sum over Hermitian eigenvalues. -/
theorem trace_mul_cfc_log_self_eq_sum_eigenvalues_log
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    trace (A * CFC.log A) =
      ∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) := by
  let U := hA.eigenvectorUnitary
  let e := hA.eigenvalues
  let D : Matrix n n ℝ := diagonal e
  let L : Matrix n n ℝ := diagonal (fun i => Real.log (e i))
  have hspec : A = Unitary.conjStarAlgAut ℝ _ U D := by
    simpa [U, e, D] using hA.spectral_theorem
  have hlog : CFC.log A = Unitary.conjStarAlgAut ℝ _ U L := by
    simpa [U, e, L] using cfc_log_eq_spectral hA
  calc
    trace (A * CFC.log A) =
        trace ((Unitary.conjStarAlgAut ℝ _ U D) *
          (Unitary.conjStarAlgAut ℝ _ U L)) := by
      rw [hlog, hspec]
    _ = trace (Unitary.conjStarAlgAut ℝ _ U (D * L)) := by
      rw [← map_mul]
    _ = trace (D * L) := by
      simp [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
      rw [trace_mul_comm (U : Matrix n n ℝ) (D * (L * star (U : Matrix n n ℝ)))]
      simp [Matrix.mul_assoc]
    _ = ∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) := by
      simp [D, L, e, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

/-- Trace of right multiplication by a diagonal matrix. -/
theorem trace_mul_diagonal (M : Matrix n n ℝ) (d : n → ℝ) :
    trace (M * diagonal d) = ∑ i, M i i * d i := by
  simp [trace, Matrix.diag]

/--
The cross log trace term `tr(A log B)` written in the eigenbasis of the Hermitian matrix `B`.
-/
theorem trace_mul_cfc_log_eq_sum_diag_conj_spectral
    (A B : Matrix n n ℝ) (hB : B.IsHermitian) :
    trace (A * CFC.log B) =
      ∑ i, (star (hB.eigenvectorUnitary : Matrix n n ℝ) * A *
          (hB.eigenvectorUnitary : Matrix n n ℝ)) i i *
        Real.log (hB.eigenvalues i) := by
  let U := hB.eigenvectorUnitary
  let L : Matrix n n ℝ := diagonal (fun i => Real.log (hB.eigenvalues i))
  have hlog : CFC.log B = Unitary.conjStarAlgAut ℝ _ U L := by
    simpa [U, L] using cfc_log_eq_spectral hB
  calc
    trace (A * CFC.log B) =
        trace (A * Unitary.conjStarAlgAut ℝ _ U L) := by
      rw [hlog]
    _ = trace ((star (U : Matrix n n ℝ) * A * (U : Matrix n n ℝ)) * L) := by
      simp only [Unitary.conjStarAlgAut_apply]
      rw [show A * (↑U * L * star ↑U) = A * ↑U * L * star ↑U by
        simp [Matrix.mul_assoc]]
      rw [trace_mul_comm (A * (U : Matrix n n ℝ) * L) (star (U : Matrix n n ℝ))]
      simp [Matrix.mul_assoc]
    _ = ∑ i, (star (U : Matrix n n ℝ) * A * (U : Matrix n n ℝ)) i i *
        Real.log (hB.eigenvalues i) := by
      rw [trace_mul_diagonal]

/-- Trace matrix relative entropy as spectral sums for Hermitian inputs. -/
theorem traceMatrixRelativeEntropy_eq_spectral_sums
    (A B : Matrix n n ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    traceMatrixRelativeEntropy A B =
      (∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i)) -
        ∑ i, (star (hB.eigenvectorUnitary : Matrix n n ℝ) * A *
            (hB.eigenvectorUnitary : Matrix n n ℝ)) i i *
          Real.log (hB.eigenvalues i) := by
  unfold traceMatrixRelativeEntropy
  rw [mul_sub, trace_sub]
  rw [trace_mul_cfc_log_self_eq_sum_eigenvalues_log hA]
  rw [trace_mul_cfc_log_eq_sum_diag_conj_spectral A B hB]

/-- For positive-definite matrices, trace relative entropy is the sum of the scalar eigenvalue
entropy terms weighted by squared overlaps. -/
theorem traceMatrixRelativeEntropy_posDef_spectral_overlap
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    let U := hA.isHermitian.eigenvectorUnitary
    let V := hB.isHermitian.eigenvectorUnitary
    let d := hA.isHermitian.eigenvalues
    let e := hB.isHermitian.eigenvalues
    let C : Matrix n n ℝ := star (U : Matrix n n ℝ) * (V : Matrix n n ℝ)
    traceMatrixRelativeEntropy A B =
      ∑ i, ∑ j, (C i j) ^ 2 * d i * (Real.log (d i) - Real.log (e j)) := by
  intro U V d e C
  let CU : unitaryGroup n ℝ := star U * V
  have hCU : (CU : Matrix n n ℝ) = C := by
    simp [CU, C, U, V]
  have hrow : ∀ i, ∑ j, (C i j) ^ 2 = 1 := by
    intro i
    simpa [hCU] using unitaryGroup_sum_sq_row CU i
  have hdiag :
      ∀ j, (star (V : Matrix n n ℝ) * A * (V : Matrix n n ℝ)) j j =
        ∑ i, d i * (C i j) ^ 2 := by
    simpa [U, V, d, C] using posDef_spectral_conj_diag_entries hA hB
  rw [traceMatrixRelativeEntropy_eq_spectral_sums A B hA.isHermitian hB.isHermitian]
  change
    (∑ i, d i * Real.log (d i)) -
      ∑ j, (star (V : Matrix n n ℝ) * A * (V : Matrix n n ℝ)) j j *
        Real.log (e j) =
      ∑ i, ∑ j, (C i j) ^ 2 * d i * (Real.log (d i) - Real.log (e j))
  simp_rw [hdiag]
  have hfirst :
      ∑ i, d i * Real.log (d i) =
        ∑ i, ∑ j, (C i j) ^ 2 * (d i * Real.log (d i)) := by
    calc
      ∑ i, d i * Real.log (d i) =
          ∑ i, (∑ j, (C i j) ^ 2) * (d i * Real.log (d i)) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [hrow i, one_mul]
      _ = ∑ i, ∑ j, (C i j) ^ 2 * (d i * Real.log (d i)) := by
        simp [Finset.sum_mul]
  have hsecond :
      ∑ j, (∑ i, d i * (C i j) ^ 2) * Real.log (e j) =
        ∑ i, ∑ j, (C i j) ^ 2 * d i * Real.log (e j) := by
    calc
      ∑ j, (∑ i, d i * (C i j) ^ 2) * Real.log (e j) =
          ∑ j, ∑ i, d i * (C i j) ^ 2 * Real.log (e j) := by
        simp [Finset.sum_mul]
      _ = ∑ i, ∑ j, d i * (C i j) ^ 2 * Real.log (e j) := by
        rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, (C i j) ^ 2 * d i * Real.log (e j) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        refine Finset.sum_congr rfl ?_
        intro j hj
        ring
  rw [hfirst, hsecond]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  ring

/-- The trace difference of positive-definite matrices is the eigenvalue difference summed
with squared eigenvector overlap weights. -/
theorem trace_sub_posDef_spectral_overlap
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    let U := hA.isHermitian.eigenvectorUnitary
    let V := hB.isHermitian.eigenvectorUnitary
    let d := hA.isHermitian.eigenvalues
    let e := hB.isHermitian.eigenvalues
    let C : Matrix n n ℝ := star (U : Matrix n n ℝ) * (V : Matrix n n ℝ)
    trace (A - B) = ∑ i, ∑ j, (C i j) ^ 2 * (d i - e j) := by
  intro U V d e C
  let CU : unitaryGroup n ℝ := star U * V
  have hCU : (CU : Matrix n n ℝ) = C := by
    simp [CU, C, U, V]
  have hrow : ∀ i, ∑ j, (C i j) ^ 2 = 1 := by
    intro i
    simpa [hCU] using unitaryGroup_sum_sq_row CU i
  have hcol : ∀ j, ∑ i, (C i j) ^ 2 = 1 := by
    intro j
    simpa [hCU] using unitaryGroup_sum_sq_col CU j
  have hfirst : ∑ i, d i = ∑ i, ∑ j, (C i j) ^ 2 * d i := by
    calc
      ∑ i, d i = ∑ i, (∑ j, (C i j) ^ 2) * d i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [hrow i, one_mul]
      _ = ∑ i, ∑ j, (C i j) ^ 2 * d i := by
        simp [Finset.sum_mul]
  have hsecond : ∑ j, e j = ∑ i, ∑ j, (C i j) ^ 2 * e j := by
    calc
      ∑ j, e j = ∑ j, (∑ i, (C i j) ^ 2) * e j := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [hcol j, one_mul]
      _ = ∑ j, ∑ i, (C i j) ^ 2 * e j := by
        simp [Finset.sum_mul]
      _ = ∑ i, ∑ j, (C i j) ^ 2 * e j := by
        rw [Finset.sum_comm]
  calc
    trace (A - B) = trace A - trace B := by
      rw [trace_sub]
    _ = ∑ i, d i - ∑ j, e j := by
      rw [hA.isHermitian.trace_eq_sum_eigenvalues, hB.isHermitian.trace_eq_sum_eigenvalues]
      simp [d, e]
    _ = ∑ i, ∑ j, (C i j) ^ 2 * (d i - e j) := by
      rw [hfirst, hsecond]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro j hj
      ring

/-- For positive-definite matrices, trace relative entropy is the trace difference plus the
left/right integral with weight `t / (1 + t)^2`. -/
theorem traceMatrixRelativeEntropy_leftRight_integral_representation
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    traceMatrixRelativeEntropy A B =
      trace (A - B) +
        ∫ t in Set.Ioi (0 : ℝ),
          (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B := by
  let U := hA.isHermitian.eigenvectorUnitary
  let V := hB.isHermitian.eigenvectorUnitary
  let d := hA.isHermitian.eigenvalues
  let e := hB.isHermitian.eigenvalues
  let C : Matrix n n ℝ := star (U : Matrix n n ℝ) * (V : Matrix n n ℝ)
  have hD :
      traceMatrixRelativeEntropy A B =
        ∑ i, ∑ j, (C i j) ^ 2 * d i * (Real.log (d i) - Real.log (e j)) := by
    simpa [U, V, d, e, C] using traceMatrixRelativeEntropy_posDef_spectral_overlap hA hB
  have htrace :
      trace (A - B) = ∑ i, ∑ j, (C i j) ^ 2 * (d i - e j) := by
    simpa [U, V, d, e, C] using trace_sub_posDef_spectral_overlap hA hB
  have hint :
      ∫ t in Set.Ioi (0 : ℝ),
          (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B =
        ∑ i, ∑ j,
          (C i j) ^ 2 * (d i * (Real.log (d i) - Real.log (e j)) - (d i - e j)) := by
    simpa [U, V, d, e, C] using
      LeftRightRelativeEntropy.integral_eq_spectral_overlap hA hB
  calc
    traceMatrixRelativeEntropy A B =
        ∑ i, ∑ j, (C i j) ^ 2 * d i * (Real.log (d i) - Real.log (e j)) := hD
    _ = (∑ i, ∑ j, (C i j) ^ 2 * (d i - e j)) +
        ∑ i, ∑ j,
          (C i j) ^ 2 * (d i * (Real.log (d i) - Real.log (e j)) - (d i - e j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j hj
      ring
    _ = trace (A - B) +
        ∫ t in Set.Ioi (0 : ℝ),
          (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B := by
      rw [htrace, hint]

/-- Klein’s inequality bounds the trace difference of two positive-definite matrices above by
their trace relative entropy. -/
theorem traceMatrixRelativeEntropy_klein
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    trace (A - B) ≤ traceMatrixRelativeEntropy A B := by
  have hrepr := traceMatrixRelativeEntropy_leftRight_integral_representation hA hB
  have hnonneg :
      0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun t : ℝ => (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hdensity : 0 ≤ t / (1 + t) ^ 2 :=
      div_nonneg (le_of_lt ht) (sq_nonneg (1 + t))
    exact mul_nonneg hdensity (leftRightRelativeEntropyIntegrand_nonneg hA hB (le_of_lt ht))
  have hintegral_nonneg :
      0 ≤ ∫ t in Set.Ioi (0 : ℝ),
        (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B :=
    setIntegral_nonneg_of_ae_restrict hnonneg
  rw [hrepr]
  exact le_add_of_nonneg_right hintegral_nonneg

/-- Trace relative entropy is jointly convex in its pair of positive-definite inputs. -/
theorem traceMatrixRelativeEntropy_jointConvex
    {A₁ A₂ B₁ B₂ : Matrix n n ℝ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let A := a • A₁ + b • A₂
    let B := a • B₁ + b • B₂
    traceMatrixRelativeEntropy A B ≤
      a * traceMatrixRelativeEntropy A₁ B₁ +
        b * traceMatrixRelativeEntropy A₂ B₂ := by
  intro A B
  have hA : A.PosDef :=
    positiveDefiniteSymmetricMatrices_convex hA₁ hA₂ ha hb hab
  have hB : B.PosDef :=
    positiveDefiniteSymmetricMatrices_convex hB₁ hB₂ ha hb hab
  let s : Set ℝ := Set.Ioi (0 : ℝ)
  let g : Matrix n n ℝ → Matrix n n ℝ → ℝ → ℝ :=
    fun A B t => (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B
  have hrepr := traceMatrixRelativeEntropy_leftRight_integral_representation hA hB
  have hrepr₁ := traceMatrixRelativeEntropy_leftRight_integral_representation hA₁ hB₁
  have hrepr₂ := traceMatrixRelativeEntropy_leftRight_integral_representation hA₂ hB₂
  have hg_int : Integrable (fun t => g A B t) (volume.restrict s) := by
    simpa [IntegrableOn, s, g] using
      integrableOn_leftRightRelativeEntropyIntegrand_posDef_density hA hB
  have hg₁_int : Integrable (fun t => g A₁ B₁ t) (volume.restrict s) := by
    simpa [IntegrableOn, s, g] using
      integrableOn_leftRightRelativeEntropyIntegrand_posDef_density hA₁ hB₁
  have hg₂_int : Integrable (fun t => g A₂ B₂ t) (volume.restrict s) := by
    simpa [IntegrableOn, s, g] using
      integrableOn_leftRightRelativeEntropyIntegrand_posDef_density hA₂ hB₂
  have hrhs_int : Integrable
      (fun t => a * g A₁ B₁ t + b * g A₂ B₂ t) (volume.restrict s) :=
    (hg₁_int.const_mul a).add (hg₂_int.const_mul b)
  have hpoint :
      g A B ≤ᵐ[volume.restrict s] fun t => a * g A₁ B₁ t + b * g A₂ B₂ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hdensity : 0 ≤ t / (1 + t) ^ 2 :=
      div_nonneg (le_of_lt ht) (sq_nonneg (1 + t))
    have hconv :=
      leftRightRelativeEntropyIntegrand_jointConvex (n := n)
        hA₁ hA₂ hB₁ hB₂ (t := t) (le_of_lt ht) (a := a) (b := b) ha hb hab
    change
      (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B ≤
        a * ((t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A₁ B₁) +
          b * ((t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A₂ B₂)
    calc
      (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B ≤
          (t / (1 + t) ^ 2) *
            (a * leftRightRelativeEntropyIntegrand t A₁ B₁ +
              b * leftRightRelativeEntropyIntegrand t A₂ B₂) := by
        exact mul_le_mul_of_nonneg_left (by simpa [A, B] using hconv) hdensity
      _ = a * ((t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A₁ B₁) +
          b * ((t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A₂ B₂) := by
        ring
  have hint_le :
      (∫ t in s, g A B t) ≤
        ∫ t in s, a * g A₁ B₁ t + b * g A₂ B₂ t :=
    setIntegral_mono_ae_restrict hg_int hrhs_int hpoint
  have hrhs_integral :
      (∫ t in s, a * g A₁ B₁ t + b * g A₂ B₂ t) =
        a * (∫ t in s, g A₁ B₁ t) + b * (∫ t in s, g A₂ B₂ t) := by
    rw [integral_add (hg₁_int.const_mul a) (hg₂_int.const_mul b)]
    simp [integral_const_mul]
  have hint_le' :
      (∫ t in s, g A B t) ≤
        a * (∫ t in s, g A₁ B₁ t) + b * (∫ t in s, g A₂ B₂ t) := by
    rw [hrhs_integral] at hint_le
    exact hint_le
  have htrace_affine :
      trace (A - B) =
        a * trace (A₁ - B₁) + b * trace (A₂ - B₂) := by
    simp [A, B, sub_eq_add_neg, trace_add, trace_smul, mul_add]
    ring
  calc
    traceMatrixRelativeEntropy A B =
        trace (A - B) + ∫ t in s, g A B t := by
      simpa [s, g] using hrepr
    _ ≤ trace (A - B) +
        (a * (∫ t in s, g A₁ B₁ t) + b * (∫ t in s, g A₂ B₂ t)) := by
      exact add_le_add le_rfl hint_le'
    _ = a * (trace (A₁ - B₁) + ∫ t in s, g A₁ B₁ t) +
        b * (trace (A₂ - B₂) + ∫ t in s, g A₂ B₂ t) := by
      rw [htrace_affine]
      ring
    _ = a * traceMatrixRelativeEntropy A₁ B₁ +
        b * traceMatrixRelativeEntropy A₂ B₂ := by
      rw [show trace (A₁ - B₁) + ∫ t in s, g A₁ B₁ t =
          traceMatrixRelativeEntropy A₁ B₁ by simpa [s, g] using hrepr₁.symm]
      rw [show trace (A₂ - B₂) + ∫ t in s, g A₂ B₂ t =
          traceMatrixRelativeEntropy A₂ B₂ by simpa [s, g] using hrepr₂.symm]

/--
Relative entropy against `exp (H + log X)` expands to the entropy against `X` minus the
linear trace term in `H`.
-/
theorem traceMatrixRelativeEntropy_exp_log_eq
    {H X A : Matrix n n ℝ} (hH : H.IsHermitian) :
    traceMatrixRelativeEntropy A (exp (H + CFC.log X)) =
      traceMatrixRelativeEntropy A X - trace (A * H) := by
  have hlogX : (CFC.log X).IsHermitian :=
    (show IsSelfAdjoint (CFC.log X) from IsSelfAdjoint.log).isHermitian
  have hK : (H + CFC.log X).IsHermitian := hH.add hlogX
  unfold traceMatrixRelativeEntropy
  rw [CFC.log_exp (H + CFC.log X) (ha := (show IsSelfAdjoint (H + CFC.log X) from hK))]
  simp [sub_eq_add_neg, mul_add, trace_add, trace_neg]
  ring

/-- The trace relative entropy of a matrix relative to itself is zero. -/
theorem traceMatrixRelativeEntropy_self (A : Matrix n n ℝ) :
    traceMatrixRelativeEntropy A A = 0 := by
  simp [traceMatrixRelativeEntropy]

/-- At `A = exp (H + log X)` for Hermitian `H`, the relative entropy of `A` with respect to
`X` equals the trace pairing with `H`. -/
theorem traceMatrixRelativeEntropy_exp_log_right_eq_trace_mul
    {H X : Matrix n n ℝ} (hH : H.IsHermitian) :
    let A : Matrix n n ℝ := exp (H + CFC.log X)
    traceMatrixRelativeEntropy A X = trace (A * H) := by
  intro A
  have hD := traceMatrixRelativeEntropy_exp_log_eq (H := H) (X := X) (A := A) hH
  have hself : traceMatrixRelativeEntropy A A = 0 := traceMatrixRelativeEntropy_self A
  change traceMatrixRelativeEntropy A A =
      traceMatrixRelativeEntropy A X - trace (A * H) at hD
  rw [hself] at hD
  linarith

end RelativeEntropyIntegrand

end Matrix
