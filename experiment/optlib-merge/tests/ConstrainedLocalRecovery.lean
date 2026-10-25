/-
Copyright (c) 2024 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Shengyang Xu, Yuxuan Wu
-/
import «experiment».«optlib-merge».tests.ConstrainedFoundationRecovery
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import ReasLib.Analysis.Calculus.Gradient.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
set_option linter.unusedSectionVars false
noncomputable section
namespace OptlibRecovery.Constrained
open Constrained_OptimizationProblem Topology InnerProductSpace Set Filter

-- Mathlib definition copyright (c) 2019 Yury Kudryashov, Apache 2.0.
-- Exact sequence definition from the source's pinned Mathlib 4.13 dependency.
-- Modern mathlib changed this definition. Only the sufficient forward inclusion
-- is proved; no definitional or two-sided equality is asserted.
def legacyPosTangentConeAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (x : E) : Set E :=
  {y : E | ∃ (c : ℕ → ℝ) (d : ℕ → E), (∀ᶠ n in atTop, x + d n ∈ s) ∧
    Tendsto c atTop atTop ∧ Tendsto (fun n => c n • d n) atTop (𝓝 y)}

lemma legacyPosTangentConeAt_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {x : E} :
    legacyPosTangentConeAt s x ⊆ posTangentConeAt s x := by
  rintro v ⟨c, d, hds, hc, hcd⟩
  have hpos : ∀ᶠ n in atTop, 0 < c n := hc.eventually_gt_atTop 0
  have hd₀ : Tendsto d atTop (𝓝 0) := by
    have h := hc.inv_tendsto_atTop.smul hcd
    simp only [zero_smul] at h
    apply h.congr'
    exact hpos.mono fun n hn => inv_smul_smul₀ (ne_of_gt hn) (d n)
  have heq : (fun n => c n • d n) =ᶠ[atTop]
      (fun n => (c n).toNNReal • d n) := by
    filter_upwards [hpos] with n hn
    simp only [NNReal.smul_def, Real.coe_toNNReal _ hn.le]
  exact mem_tangentConeAt_of_seq atTop (fun n => (c n).toNNReal) d hd₀ hds
    (hcd.congr' heq)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {τ σ : Finset ℕ} {p : Constrained_OptimizationProblem E τ σ}

lemma posTangentCone_localmin_inner_pos {f : E → ℝ} {loc : E}
    (hl : IsLocalMinOn f p.FeasSet loc) (hf : DifferentiableAt ℝ f loc) :
    ∀ v ∈ legacyPosTangentConeAt p.FeasSet loc,
      ⟪gradient f loc, v⟫_ℝ ≥ (0 : ℝ) := by
  intro v hv
  simpa only [toDual_apply_apply] using hl.hasFDerivWithinAt_nonneg
    hf.hasGradientAt.hasFDerivAt.hasFDerivWithinAt (legacyPosTangentConeAt_subset hv)

theorem linearized_feasible_directions_contain_tagent_cone {x : E} (xf : x ∈ p.FeasSet)
    (diffable : ∀ i ∈ τ, DifferentiableAt ℝ (equality_constraints p i) x)
    (diffable₂ : ∀ i ∈ σ, DifferentiableAt ℝ (inequality_constraints p i) x) :
    legacyPosTangentConeAt p.FeasSet x ⊆ p.linearized_feasible_directions x := by
  intro v hv
  change (∀ i ∈ τ, ⟪gradient (equality_constraints p i) x, v⟫_ℝ = 0) ∧
    ∀ j ∈ σ ∩ p.active_set x, 0 ≤ ⟪gradient (inequality_constraints p j) x, v⟫_ℝ
  constructor
  · intro i hi
    have hmin : IsMinOn (equality_constraints p i) p.FeasSet x := by
      intro y hy
      change p.equality_constraints i x ≤ p.equality_constraints i y
      rw [xf.2.1 i hi, hy.2.1 i hi]
    have hmax : IsMaxOn (equality_constraints p i) p.FeasSet x := by
      intro y hy
      change p.equality_constraints i y ≤ p.equality_constraints i x
      rw [xf.2.1 i hi, hy.2.1 i hi]
    have hn := hmin.localize.hasFDerivWithinAt_nonneg
      (diffable i hi).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
      (legacyPosTangentConeAt_subset hv)
    have hp := hmax.localize.hasFDerivWithinAt_nonpos
      (diffable i hi).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
      (legacyPosTangentConeAt_subset hv)
    simpa only [toDual_apply_apply] using le_antisymm hp hn
  · intro j hj
    obtain ⟨hjσ, hja⟩ := Finset.mem_inter.mp hj
    have hjnotτ : j ∉ τ := by
      intro hjτ
      have hmem := Finset.mem_inter.mpr ⟨hjτ, hjσ⟩
      simpa [p.eq_ine_not_intersect] using hmem
    have hzero : inequality_constraints p j x = 0 := by
      obtain h | h := Finset.mem_union.mp hja
      · exact False.elim (hjnotτ h)
      · exact (Finset.mem_filter.mp h).2
    have hmin : IsMinOn (inequality_constraints p j) p.FeasSet x := by
      intro y hy
      rw [hzero]
      exact hy.2.2 j hjσ
    exact posTangentCone_localmin_inner_pos hmin.localize (diffable₂ j hjσ) v hv

theorem local_Minimum_TangentCone (loc : E) (hl : p.Local_Minimum loc)
    (hf : Differentiable ℝ p.objective) :
    ∀ v ∈ legacyPosTangentConeAt p.FeasSet loc,
      ⟪gradient p.objective loc, v⟫_ℝ ≥ (0 : ℝ) :=
  posTangentCone_localmin_inner_pos hl.2 (hf loc)

theorem local_Minimum_TangentCone' (loc : E) (hl : p.Local_Minimum loc)
    (hf : Differentiable ℝ p.objective) :
    legacyPosTangentConeAt p.FeasSet loc ∩
      {d | ⟪gradient p.objective loc, d⟫_ℝ < (0 : ℝ)} = ∅ := by
  ext d
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro hd
  exact (not_lt_of_ge (local_Minimum_TangentCone loc hl hf d hd.1)) hd.2
end OptlibRecovery.Constrained

namespace OptlibRecovery.Constrained
open Constrained_OptimizationProblem Topology InnerProductSpace Set Filter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [hcomplete : CompleteSpace E]
variable {τ σ : Finset ℕ} {p : Constrained_OptimizationProblem E τ σ}
include hcomplete

lemma contdiff_equiv {x : E} (c : E → ℝ) (hc : ContDiffAt ℝ (1 : ℕ) c x) :
    ∃ (c' : E → E), (∀ᶠ y in 𝓝 x, HasGradientAt c (c' y) y) ∧ ContinuousAt c' x := by
  exact ⟨gradient c, (hc.eventually (by simp)).mono
    (fun y hy => hy.differentiableAt_one.hasGradientAt),
    hc.continuousAt_gradient (by simp)⟩

lemma diffable_of_hasgradient_nhds {x : E} {μ : Finset ℕ}
    {c : (i : ℕ) → E → ℝ} (gradci : ∀ i ∈ μ, ContDiffAt ℝ 1 (c i) x) :
    ∀ i ∈ μ, DifferentiableAt ℝ (c i) x :=
  fun i hi => (gradci i hi).differentiableAt_one

lemma LICQ_inactive_nhds (x : E) (xf : x ∈ p.FeasSet)
    (gradci : ∀ i ∈ σ, ContDiffAt ℝ 1 (inequality_constraints p i) x) :
    ∃ ε > 0, ∀ i ∈ σ \ (p.active_set x), ∀ z ∈ Metric.ball x ε,
      0 < p.inequality_constraints i z := by
  have hevent : ∀ᶠ z in 𝓝 x, ∀ i ∈ σ \ p.active_set x,
      0 < p.inequality_constraints i z := by
    apply (Filter.eventually_all_finset _).mpr
    intro i hi
    obtain ⟨hiσ, hia⟩ := Finset.mem_sdiff.mp hi
    have hnz : p.inequality_constraints i x ≠ 0 := by
      intro hz
      apply hia
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiσ, hz⟩)
    have hpos : 0 < p.inequality_constraints i x :=
      lt_of_le_of_ne (xf.2.2 i hiσ) (Ne.symm hnz)
    exact continuousAt_const.eventually_lt (gradci i hiσ).continuousAt hpos
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hevent
  exact ⟨ε, hε, fun i hi z hz => hb hz i hi⟩

lemma contdiff_hasgradientat (x : E) (c : E → ℝ) (hc : ContDiffAt ℝ 1 c x) :
    ∀ᶠ y in 𝓝 x, HasGradientAt c (gradient c y) y :=
  (hc.eventually (by simp)).mono fun y hy => hy.differentiableAt_one.hasGradientAt

lemma LICQ_nhds_grad (x : E)
    (conte : ∀ i ∈ τ, ContDiffAt ℝ 1 (equality_constraints p i) x)
    (conti : ∀ i ∈ σ, ContDiffAt ℝ 1 (inequality_constraints p i) x) :
    ∀ᶠ y in 𝓝 x,
    (∀ i ∈ τ, HasGradientAt (equality_constraints p i)
      (gradient (equality_constraints p i) y) y) ∧
    (∀ i ∈ σ, HasGradientAt (inequality_constraints p i)
      (gradient (inequality_constraints p i) y) y) := by
  exact ((Filter.eventually_all_finset _).mpr (fun i hi =>
    contdiff_hasgradientat x _ (conte i hi))).and
    ((Filter.eventually_all_finset _).mpr (fun i hi =>
      contdiff_hasgradientat x _ (conti i hi)))

lemma StrictFderivAt_of_FderivAt_of_ContinuousAt
    {x : E} {c : E → ℝ} (hcd : ContDiffAt ℝ (1 : ℕ) c x) :
    (fun p_1 : E × E ↦ c p_1.1 - c p_1.2 - ⟪gradient c x, p_1.1 - p_1.2⟫_ℝ)
      =o[𝓝 (x, x)] fun p ↦ p.1 - p.2 := by
  simpa only [toDual_apply_apply] using
    (hcd.hasStrictFDerivAt' hcd.differentiableAt_one.hasGradientAt.hasFDerivAt
      (by simp)).isLittleO
end OptlibRecovery.Constrained
