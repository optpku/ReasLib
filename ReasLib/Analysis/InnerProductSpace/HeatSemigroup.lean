/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.HilbertBasis
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Heat semigroups on a Hilbert basis

A nonnegative eigenvalue function defines a contraction semigroup on the
nonnegative half-line. It acts on each coefficient by multiplication by
the corresponding exponential. The value at negative times is set to zero.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b : HilbertBasis ι ℝ X) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)

include hlam in
theorem norm_heatCoeff_le_one {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    ‖Real.exp (-lam i * t)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hlam i)) ht

/-- The heat semigroup for a nonnegative spectrum in a real Hilbert basis. -/
def heatSemigroup (t : ℝ) : X →L[ℝ] X :=
  if ht : 0 ≤ t then
    b.multiplier b (fun i ↦ Real.exp (-lam i * t)) zero_le_one (norm_heatCoeff_le_one hlam ht)
  else 0

theorem hasSum_heatSemigroup {t : ℝ} (ht : 0 ≤ t) (v : X) :
    HasSum (fun i ↦ Real.exp (-lam i * t) • ⟪b i, v⟫_ℝ • b i) (b.heatSemigroup hlam t v) := by
  rw [heatSemigroup, dite_eq_left ht]
  exact b.hasSum_multiplier b _ _ _ v

theorem heatSemigroup_apply_of_nonneg {t : ℝ} (ht : 0 ≤ t) (v : X) :
    b.heatSemigroup hlam t v = ∑' i, Real.exp (-lam i * t) • ⟪b i, v⟫_ℝ • b i :=
  (b.hasSum_heatSemigroup hlam ht v).tsum_eq.symm

theorem heatSemigroup_repr_apply {t : ℝ} (ht : 0 ≤ t) (v : X) (i : ι) :
    b.repr (b.heatSemigroup hlam t v) i = Real.exp (-lam i * t) * b.repr v i := by
  rw [heatSemigroup, dite_eq_left ht]
  exact b.repr_multiplier b _ _ _ v i

theorem heatSemigroup_inner_apply {t : ℝ} (ht : 0 ≤ t) (v : X) (i : ι) :
    ⟪b i, b.heatSemigroup hlam t v⟫_ℝ = Real.exp (-lam i * t) * ⟪b i, v⟫_ℝ := by
  simpa only [b.repr_apply_apply] using b.heatSemigroup_repr_apply hlam ht v i

theorem heatSemigroup_of_neg {t : ℝ} (ht : t < 0) : b.heatSemigroup hlam t = 0 :=
  dite_eq_right (not_le.mpr ht)

theorem heatSemigroup_opNorm_le_one (t : ℝ) : ‖b.heatSemigroup hlam t‖ ≤ 1 := by
  unfold heatSemigroup
  split
  · exact b.norm_multiplier_le b _ _ _
  · rw [norm_zero]
    exact zero_le_one

theorem heatSemigroup_apply_basis {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    b.heatSemigroup hlam t (b i) = Real.exp (-lam i * t) • b i := by
  rw [heatSemigroup, dite_eq_left ht]
  exact b.multiplier_basis b _ _ _ i

theorem heatSemigroup_isSelfAdjoint [CompleteSpace X] (t : ℝ) :
    IsSelfAdjoint (b.heatSemigroup hlam t) := by
  unfold heatSemigroup
  split
  · exact b.multiplier_isSelfAdjoint _ _ _
  · exact IsSelfAdjoint.zero _

@[simp] theorem heatSemigroup_zero : b.heatSemigroup hlam 0 = ContinuousLinearMap.id ℝ X := by
  apply b.ext_continuousLinearMap
  intro i
  rw [b.heatSemigroup_apply_basis hlam le_rfl, mul_zero, Real.exp_zero, one_smul]
  rfl

theorem heatSemigroup_add {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    b.heatSemigroup hlam (t + s) =
      (b.heatSemigroup hlam t).comp (b.heatSemigroup hlam s) := by
  apply b.ext_continuousLinearMap
  intro i
  rw [b.heatSemigroup_apply_basis hlam (add_nonneg ht hs), ContinuousLinearMap.comp_apply,
    b.heatSemigroup_apply_basis hlam hs, map_smul, b.heatSemigroup_apply_basis hlam ht,
    smul_smul, mul_add, Real.exp_add, mul_comm (Real.exp _)]

theorem heatSemigroup_continuousOn (v : X) :
    ContinuousOn (fun t ↦ b.heatSemigroup hlam t v) (Set.Ici 0) := by
  refine b.continuousOn_apply_of_basis (b.heatSemigroup hlam)
    (fun t _ ↦ b.heatSemigroup_opNorm_le_one hlam t) (fun i ↦ ?_) v
  have hc : Continuous (fun t ↦ Real.exp (-lam i * t) • b i) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const
  exact hc.continuousOn.congr fun t ht ↦ b.heatSemigroup_apply_basis hlam ht i

theorem heatSemigroup_continuous_at_zero (v : X) :
    Tendsto (fun t ↦ b.heatSemigroup hlam t v) (𝓝[≥] 0) (𝓝 v) := by
  have h := b.heatSemigroup_continuousOn hlam v 0 Set.self_mem_Ici
  simpa only [ContinuousWithinAt, heatSemigroup_zero, ContinuousLinearMap.id_apply] using h

end HilbertBasis

end
