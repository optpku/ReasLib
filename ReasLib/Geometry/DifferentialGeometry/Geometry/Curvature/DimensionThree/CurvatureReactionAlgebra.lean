/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.LinearAlgebra.Matrix.Adjugate.FinThree
import ReasLib.Analysis.Matrix.OrderedSpectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open scoped BigOperators RealInnerProductSpace

def curvatureOperatorReaction3
    (A : Matrix (Fin 3) (Fin 3) Real) : Matrix (Fin 3) (Fin 3) Real :=
  A * A + A.adjugate

/-- Hamilton's normalization uses twice the quadratic curvature reaction. -/
def hamiltonIveyMatrixReaction (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 : ℝ) • curvatureOperatorReaction3 A

theorem curvatureOperatorReaction3_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    curvatureOperatorReaction3 (c • A) = c ^ 2 • curvatureOperatorReaction3 A := by
  simp [curvatureOperatorReaction3, Matrix.adjugate_smul, smul_add, smul_smul, sq]

def curvatureOperatorReactionEndomorphism3
    {V : Type*} [AddCommGroup V] [Module Real V]
    [finite : FiniteDimensional Real V]
    (A : V →ₗ[Real] V) : V →ₗ[Real] V :=
  let _ := finite
  (2 : Real) • (A.comp A) - (LinearMap.trace Real V A) • A +
      (((LinearMap.trace Real V A) ^ 2 - LinearMap.trace Real V (A.comp A)) / (2 : Real)) •
        LinearMap.id

theorem curvatureOperatorReactionEndomorphism3_commute
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] V) :
    Commute A (curvatureOperatorReactionEndomorphism3 A) := by
  change A.comp (curvatureOperatorReactionEndomorphism3 A) =
    (curvatureOperatorReactionEndomorphism3 A).comp A
  unfold curvatureOperatorReactionEndomorphism3
  ext v
  simp

theorem curvatureOperatorReactionEndomorphism3_smul
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (r : ℝ) (A : V →ₗ[ℝ] V) :
    curvatureOperatorReactionEndomorphism3 (r • A) =
      r ^ 2 • curvatureOperatorReactionEndomorphism3 A := by
  have hsq : (r • A).comp (r • A) = r ^ 2 • A.comp A := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul, pow_two]
  unfold curvatureOperatorReactionEndomorphism3
  rw [hsq]
  simp only [map_smul, smul_eq_mul, smul_add, smul_sub, smul_smul]
  module

theorem trace_curvatureOperatorReactionEndomorphism3
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 3) (A : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V (curvatureOperatorReactionEndomorphism3 A) =
      ((LinearMap.trace ℝ V A) ^ 2 + LinearMap.trace ℝ V (A.comp A)) / 2 := by
  unfold curvatureOperatorReactionEndomorphism3
  simp only [map_add, map_sub, map_smul, smul_eq_mul, LinearMap.trace_id, hdim,
    Nat.cast_ofNat]
  ring

theorem curvatureOperatorReactionEndomorphism3_smul_id
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 3) (r : ℝ) :
    curvatureOperatorReactionEndomorphism3 (r • (LinearMap.id : V →ₗ[ℝ] V)) =
      (2 * r ^ 2) • LinearMap.id := by
  have hsq : (r • (LinearMap.id : V →ₗ[ℝ] V)).comp (r • LinearMap.id) =
      (r * r) • LinearMap.id := by
    ext v
    simp [smul_smul]
  unfold curvatureOperatorReactionEndomorphism3
  rw [hsq]
  simp only [map_smul, LinearMap.trace_id, hdim, Nat.cast_ofNat]
  rw [smul_smul, smul_smul, ← sub_smul, ← add_smul]
  congr 1
  ring


theorem curvatureOperatorReactionEndomorphism3_conj
    {W W' : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup W'] [Module ℝ W'] [FiniteDimensional ℝ W']
    (e : W ≃ₗ[ℝ] W') (A : W →ₗ[ℝ] W) :
    curvatureOperatorReactionEndomorphism3 (e.conj A) =
      e.conj (curvatureOperatorReactionEndomorphism3 A) := by
  unfold curvatureOperatorReactionEndomorphism3
  rw [← e.conj_comp, LinearMap.trace_conj', LinearMap.trace_conj']
  simp only [map_add, map_sub, map_smul, e.conj_comp, e.conj_id]


section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem curvatureOperatorReactionEndomorphism3_isSymmetric
    (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) :
    (curvatureOperatorReactionEndomorphism3 A).IsSymmetric := by
  have hsq : (A.comp A).IsSymmetric := by
    intro x y
    change ⟪A (A x), y⟫ = ⟪x, A (A y)⟫
    rw [hA, hA]
  exact ((hsq.smul (by simp)).sub (hA.smul (by simp))).add
    (LinearMap.IsSymmetric.id.smul (by simp))

def curvatureOperatorReactionSelfAdjoint3 (A : selfAdjoint (E →L[ℝ] E)) :
    selfAdjoint (E →L[ℝ] E) :=
  ⟨(curvatureOperatorReactionEndomorphism3 (A : E →L[ℝ] E).toLinearMap).toContinuousLinearMap,
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (curvatureOperatorReactionEndomorphism3_isSymmetric _
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp A.property))⟩

theorem curvatureOperatorReactionSelfAdjoint3_coe (A : selfAdjoint (E →L[ℝ] E)) :
    (curvatureOperatorReactionSelfAdjoint3 A : E →L[ℝ] E) =
      (curvatureOperatorReactionEndomorphism3 (A : E →L[ℝ] E).toLinearMap).toContinuousLinearMap := rfl

theorem curvatureOperatorReactionSelfAdjoint3_smul
    (r : ℝ) (A : selfAdjoint (E →L[ℝ] E)) :
    curvatureOperatorReactionSelfAdjoint3 (r • A) =
      r ^ 2 • curvatureOperatorReactionSelfAdjoint3 A := by
  apply Subtype.ext
  change (curvatureOperatorReactionEndomorphism3
    (r • (A : E →L[ℝ] E).toLinearMap)).toContinuousLinearMap =
    r ^ 2 • (curvatureOperatorReactionEndomorphism3
      (A : E →L[ℝ] E).toLinearMap).toContinuousLinearMap
  rw [curvatureOperatorReactionEndomorphism3_smul]
  rfl

end

private theorem curvatureOperatorReaction3_eq_trace_polynomial
    (A : Matrix (Fin 3) (Fin 3) Real) :
    curvatureOperatorReaction3 A =
      (2 : Real) • (A * A) - A.trace • A +
        ((A.trace ^ 2 - (A * A).trace) / (2 : Real)) •
          (1 : Matrix (Fin 3) (Fin 3) Real) := by
  unfold curvatureOperatorReaction3
  rw [Matrix.adjugate_fin_three_eq_sq_sub_trace_smul_add_secondElementarySymmetric,
    Matrix.secondElementarySymmetric, two_smul]
  abel

theorem trace_curvatureOperatorReaction3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (curvatureOperatorReaction3 A).trace = (A.trace ^ 2 + (A * A).trace) / 2 := by
  rw [curvatureOperatorReaction3, Matrix.trace_add, Matrix.trace_adjugate_fin_three,
    Matrix.secondElementarySymmetric]
  ring

theorem curvatureOperatorReactionEndomorphism3_toMatrix
    {V : Type*} [AddCommGroup V] [Module Real V] [FiniteDimensional Real V]
    (basis : Module.Basis (Fin 3) Real V) (A : V →ₗ[Real] V) :
    LinearMap.toMatrix basis basis (curvatureOperatorReactionEndomorphism3 A) =
      curvatureOperatorReaction3 (LinearMap.toMatrix basis basis A) := by
  classical
  let B := LinearMap.toMatrix basis basis A
  have htrace : LinearMap.trace Real V A = B.trace :=
    LinearMap.trace_eq_matrix_trace Real basis A
  have htraceSq : LinearMap.trace Real V (A.comp A) = (B * B).trace := by
    rw [LinearMap.trace_eq_matrix_trace Real basis, LinearMap.toMatrix_comp basis basis basis]
  unfold curvatureOperatorReactionEndomorphism3
  simp only [map_add, map_sub, map_smul, LinearMap.toMatrix_id]
  rw [LinearMap.toMatrix_comp basis basis basis, htrace, htraceSq]
  exact (curvatureOperatorReaction3_eq_trace_polynomial B).symm

theorem curvatureOperatorReaction3_diagonal (l1 l2 l3 : Real) :
    curvatureOperatorReaction3 (Matrix.diagonal ![l1, l2, l3]) =
      Matrix.diagonal
        ![l1 ^ 2 + l2 * l3, l2 ^ 2 + l1 * l3, l3 ^ 2 + l1 * l2] := by
  rw [curvatureOperatorReaction3, Matrix.adjugate_fin_three, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, mul_comm]

theorem trace_curvatureOperatorReactionEndomorphism3_eq_eigenvalues
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) :
    LinearMap.trace ℝ E (curvatureOperatorReactionEndomorphism3 A) =
      (hA.eigenvalues hdim 0) ^ 2 + (hA.eigenvalues hdim 1) ^ 2 +
      (hA.eigenvalues hdim 2) ^ 2 +
      hA.eigenvalues hdim 0 * hA.eigenvalues hdim 1 +
      hA.eigenvalues hdim 0 * hA.eigenvalues hdim 2 +
      hA.eigenvalues hdim 1 * hA.eigenvalues hdim 2 := by
  let b := (hA.eigenvectorBasis hdim).toBasis
  have hdiag : LinearMap.toMatrix b b A =
      Matrix.diagonal ![hA.eigenvalues hdim 0, hA.eigenvalues hdim 1,
        hA.eigenvalues hdim 2] := by
    rw [hA.toMatrix_eigenvectorBasis hdim]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [LinearMap.trace_eq_matrix_trace ℝ b, curvatureOperatorReactionEndomorphism3_toMatrix,
    hdiag, curvatureOperatorReaction3_diagonal]
  simp only [Matrix.trace, Matrix.diag_diagonal, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem curvatureOperatorReaction3_orthogonal_conj
    (O A : Matrix (Fin 3) (Fin 3) Real) (hO : O * O.transpose = 1) :
    curvatureOperatorReaction3 (O * A * O.transpose) =
      O * curvatureOperatorReaction3 A * O.transpose := by
  rw [curvatureOperatorReaction3, curvatureOperatorReaction3, Matrix.adjugate_conj_of_mul_eq_one hO,
    Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc O.transpose O, mul_eq_one_comm.mp hO, Matrix.one_mul]

theorem curvatureOperatorReaction3_commute
    (A : Matrix (Fin 3) (Fin 3) Real) :
    Commute A (curvatureOperatorReaction3 A) := by
  change A * curvatureOperatorReaction3 A = curvatureOperatorReaction3 A * A
  unfold curvatureOperatorReaction3
  rw [mul_add, add_mul, Matrix.mul_adjugate, Matrix.adjugate_mul]
  simp [mul_assoc]

theorem curvatureOperatorReaction3_posSemidef
    {A : Matrix (Fin 3) (Fin 3) Real} (hA : A.PosSemidef) :
    (curvatureOperatorReaction3 A).PosSemidef := by
  simpa only [curvatureOperatorReaction3, sq] using (hA.pow 2).add hA.adjugate

theorem curvatureOperatorReaction3_diagonal_rank_two_null_direction
    (a b : Real) :
    curvatureOperatorReaction3 (Matrix.diagonal ![a, b, 0]) 2 2 = a * b := by
  rw [curvatureOperatorReaction3_diagonal]
  simp [Matrix.diagonal]

theorem curvatureOperatorReaction3_diagonal_rank_two_null_direction_pos
    {a b : Real} (ha : 0 < a) (hb : 0 < b) :
    0 < curvatureOperatorReaction3 (Matrix.diagonal ![a, b, 0]) 2 2 := by
  rw [curvatureOperatorReaction3_diagonal_rank_two_null_direction]
  exact mul_pos ha hb

theorem curvatureOperatorReaction3_diagonal_rank_two_excluded
    {a b : Real} (ha : 0 < a) (hb : 0 < b)
    (hnull : curvatureOperatorReaction3 (Matrix.diagonal ![a, b, 0]) 2 2 = 0) :
    False := by
  have hpos := curvatureOperatorReaction3_diagonal_rank_two_null_direction_pos ha hb
  linarith

theorem curvatureOperatorReaction3_posDef_of_rank_two
    {A : Matrix (Fin 3) (Fin 3) Real} (hA : A.PosSemidef) (hrank : A.rank = 2) :
    (curvatureOperatorReaction3 A).PosDef := by
  simpa only [curvatureOperatorReaction3, sq] using
    hA.posDef_pow_add_adjugate (by rw [hrank, Fintype.card_fin]) 2

section

theorem curvatureOperatorReactionEndomorphism3_apply_of_eigenvector
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] V) {v : V} {ν : ℝ} (hv : A v = ν • v) :
    curvatureOperatorReactionEndomorphism3 A v =
      (2 * ν ^ 2 - LinearMap.trace ℝ V A * ν +
        ((LinearMap.trace ℝ V A) ^ 2 - LinearMap.trace ℝ V (A.comp A)) / 2) • v := by
  unfold curvatureOperatorReactionEndomorphism3
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.id_apply, hv, map_smul, smul_smul]
  module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem trace_pair_eq_eigenvalues
    {n : ℕ} (hdim : Module.finrank ℝ V = n) (A : V →ₗ[ℝ] V) (hA : A.IsSymmetric) :
    LinearMap.trace ℝ V A = ∑ i, hA.eigenvalues hdim i ∧
      LinearMap.trace ℝ V (A.comp A) = ∑ i, (hA.eigenvalues hdim i) ^ 2 := by
  let b := (hA.eigenvectorBasis hdim).toBasis
  have hd : LinearMap.toMatrix b b A = Matrix.diagonal (hA.eigenvalues hdim) :=
    hA.toMatrix_eigenvectorBasis hdim
  constructor
  · exact hA.trace_eq_sum_eigenvalues hdim
  · rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_comp b b b, hd,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp only [pow_two]

theorem curvatureOperatorReactionEndomorphism3_apply_of_eigenvalues_last
    (hdim : Module.finrank ℝ V = 3) (A : V →ₗ[ℝ] V) (hA : A.IsSymmetric)
    {v : V} (hv : A v = hA.eigenvalues hdim 2 • v) :
    curvatureOperatorReactionEndomorphism3 A v =
      ((hA.eigenvalues hdim 2) ^ 2 +
        hA.eigenvalues hdim 0 * hA.eigenvalues hdim 1) • v := by
  have ht := trace_pair_eq_eigenvalues hdim A hA
  simp only [Fin.sum_univ_three] at ht
  rw [curvatureOperatorReactionEndomorphism3_apply_of_eigenvector A hv, ht.1, ht.2]
  congr 1
  ring

end


/-- On the null space the quadratic term vanishes, leaving only the adjugate. -/
theorem curvatureOperatorReaction3_ker_le_iff
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker (curvatureOperatorReaction3 A).mulVecLin ↔
      A.rank ≠ 2 := by
  have h := hA.ker_le_ker_adjugate_iff
  rw [Fintype.card_fin, show A.rank + 1 ≠ 3 ↔ A.rank ≠ 2 by omega] at h
  rw [← h]
  have he (v : Fin 3 → ℝ) (hv : A.mulVec v = 0) :
      (curvatureOperatorReaction3 A).mulVec v = A.adjugate.mulVec v := by
    rw [curvatureOperatorReaction3, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero, zero_add]
  exact ⟨fun hh v hv => (he v hv).symm.trans (hh hv),
    fun hh v hv => (he v hv).trans (hh hv)⟩

theorem curvatureOperator_rank_trichotomy_of_null_reaction
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian)
    (hnull : LinearMap.ker A.mulVecLin ≤
      LinearMap.ker (hamiltonIveyMatrixReaction A).mulVecLin) :
    A.rank = 0 ∨ A.rank = 1 ∨ A.rank = 3 := by
  have hr : A.rank ≤ 3 := A.rank_le_card_width
  have hn : A.rank ≠ 2 := by
    apply (curvatureOperatorReaction3_ker_le_iff hA).mp
    intro v hv
    have hq : (hamiltonIveyMatrixReaction A).mulVec v = 0 := hnull hv
    rw [hamiltonIveyMatrixReaction, Matrix.smul_mulVec] at hq
    exact (smul_eq_zero.mp hq).resolve_left (by norm_num)
  omega

end DifferentialGeometry.Geometry.Curvature.DimensionThree
