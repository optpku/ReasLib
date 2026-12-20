/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Multilinear.Basis
public import ReasLib.Analysis.InnerProductSpace.HilbertSchmidt
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Multilinear Hilbert–Schmidt bounds

The input spaces can differ from slot to slot. The estimate also applies to forms of
degree zero and to vector-valued maps.
-/

public section

open scoped InnerProductSpace
open Finset

variable {𝕜 J F : Type*} [RCLike 𝕜] [Fintype J] [DecidableEq J]
  {E : J → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace 𝕜 (E k)]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ι : J → Type*} [∀ k, Fintype (ι k)]

/-- The operator norm is bounded by the Euclidean norm of all basis evaluations. -/
theorem ContinuousMultilinearMap.opNorm_sq_le_sum_norm_sq_basis
    (A : ContinuousMultilinearMap 𝕜 E F) (b : ∀ k, OrthonormalBasis (ι k) 𝕜 (E k)) :
    ‖A‖ ^ 2 ≤ ∑ i : ∀ k, ι k, ‖A (fun k => b k (i k))‖ ^ 2 := by
  let S := ∑ i : ∀ k, ι k, ‖A (fun k => b k (i k))‖ ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (A.opNorm_le_bound (Real.sqrt_nonneg S) ?_) 2).trans_eq (Real.sq_sqrt hS)
  intro v
  let c (k : J) (i : ι k) := ⟪b k i, v k⟫_𝕜
  have hAv : A v = ∑ i : ∀ k, ι k, (∏ k, c k (i k)) • A (fun k => b k (i k)) := by
    simpa [c, OrthonormalBasis.repr_apply_apply] using A.toMultilinearMap.apply_eq_sum_basis (fun k => (b k).toBasis) v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (prod_nonneg fun _ _ => norm_nonneg _))).mp
  rw [hAv, mul_pow, Real.sq_sqrt hS]
  refine (norm_sum_smul_sq_le (fun i : ∀ k, ι k => ∏ k, c k (i k))
    (fun i => A (fun k => b k (i k)))).trans_eq ?_
  simp_rw [norm_prod, ← prod_pow]
  rw [← Fintype.prod_sum (fun k i => ‖c k i‖ ^ 2)]
  simp only [c, OrthonormalBasis.sum_sq_norm_inner_right, S]

end
