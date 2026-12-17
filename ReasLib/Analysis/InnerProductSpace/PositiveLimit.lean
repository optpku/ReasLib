/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-! # Zero eigenvalue at a positive semidefinite limit -/

public section

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A zero of the nonnegative quadratic form of a symmetric operator is in
the kernel. Use all real multiples of the zero direction as test points. -/
theorem LinearMap.IsSymmetric.map_eq_zero_of_nonneg_of_inner_eq_zero
    {A : E →ₗ[ℝ] E} (hs : A.IsSymmetric) (hp : ∀ z, 0 ≤ inner ℝ z (A z))
    {v : E} (hv : inner ℝ v (A v) = 0) : A v = 0 := by
  by_contra hne
  let t := -(inner ℝ (A v) (A (A v)) + 1) / (2 * ‖A v‖^2)
  have ht : t * (2 * ‖A v‖^2) = -(inner ℝ (A v) (A (A v)) + 1) :=
    div_mul_cancel₀ _ (by have := norm_pos_iff.mpr hne; positivity)
  have h := hp (A v + t • v)
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    hv, ← hs v (A v), real_inner_self_eq_norm_sq] at h
  linarith

/-- If the symmetric limit of a sequence of operators has nonnegative quadratic
form and arbitrarily late operators admit negative directions, the limit is
singular. No joint choice of eigenbases is needed. -/
theorem Module.End.HasEigenvalue.zero_of_frequently_negative [ProperSpace E]
    {B : ℕ → E →L[ℝ] E} {A : E →L[ℝ] E}
    (ht : Tendsto B atTop (𝓝 A)) (hs : A.IsSymmetric)
    (hp : ∀ v, 0 ≤ inner ℝ v (A v))
    (hn : ∃ᶠ k in atTop, ∃ v, inner ℝ v (B k v) < 0) :
    Module.End.HasEigenvalue A.toLinearMap 0 := by
  have h (n : ℕ) : ∃ k ≥ n, ∃ v ∈ Metric.sphere (0 : E) 1, inner ℝ v (B k v) < 0 := by
    obtain ⟨k, hk, v, hv⟩ := frequently_atTop.mp hn n
    have hne : v ≠ 0 := by rintro rfl; simp at hv
    have hpos := inv_pos.mpr (norm_pos_iff.mpr hne)
    refine ⟨k, hk, ‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hpos.le]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
    · rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg hpos (mul_neg_of_pos_of_neg hpos hv)
  choose k hk v hv hneg using h
  have htop : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨w, hw, φ, hφ, hw'⟩ := (isCompact_sphere _ _).tendsto_subseq hv
  have hBw : Tendsto (fun i => B (k (φ i)) (v (φ i))) atTop (𝓝 (A w)) :=
    (Continuous.clm_apply continuous_fst continuous_snd).continuousAt.tendsto.comp
      (((ht.comp htop).comp hφ.tendsto_atTop).prodMk_nhds hw')
  have hq : inner ℝ w (A w) ≤ 0 :=
    le_of_tendsto (hw'.inner hBw) (Eventually.of_forall fun i => (hneg (φ i)).le)
  have hw0 : w ≠ 0 := by
    rw [Metric.mem_sphere, dist_zero_right] at hw
    exact norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := w)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hw0⟩
  rw [zero_smul]
  exact hs.map_eq_zero_of_nonneg_of_inner_eq_zero hp (hq.antisymm (hp w))
