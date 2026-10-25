/-
Copyright (c) 2024 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
import ReasLib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Basic
noncomputable section
open Set Topology Filter Metric Bornology
namespace OptlibRecovery.FiniteConvex
section Boundedness
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {x₀ : X} {r : ℝ} {f : X → ℝ}

-- OPTLIB-0397; original statement including section assumptions.
lemma Bounded_of_UpperBounded (hf : ConvexOn ℝ (ball x₀ r) f)
    (f_upperbounded: BddAbove (f '' (ball x₀ r))) : IsBounded (f '' (ball x₀ r)) := by
  exact hf.isBounded_image_ball_of_bddAbove f_upperbounded

-- OPTLIB-0398; original statement including section assumptions.
lemma Lipschitz_of_Bounded [T0Space X](hf : ConvexOn ℝ (ball x₀ r) f)
    (f_bounded: IsBounded (f '' (ball x₀ r)))
    {ε : ℝ}(hε :0 < ε ∧ ε < r): ∃ K , LipschitzOnWith K f (ball x₀ (r - ε)) := by
  letI : NormedAddCommGroup X :=
    NormedAddCommGroup.ofSeparation fun z hz =>
      (Metric.inseparable_iff.mpr
        (show dist z 0 = 0 by
          simpa only [dist_eq_norm, sub_zero] using hz)).eq
  exact hf.exists_lipschitzOnWith_of_isBounded (by linarith [hε.1]) f_bounded

-- OPTLIB-0399; original statement including section assumptions.
theorem Lipschitz_of_UpperBounded [T0Space X](hf : ConvexOn ℝ (ball x₀ r) f)
    (f_upperbounded: BddAbove (f '' (ball x₀ r)))
    {ε : ℝ}(hε :0 < ε ∧ ε < r): ∃ K , LipschitzOnWith K f (ball x₀ (r - ε)) := by
  letI : NormedAddCommGroup X :=
    NormedAddCommGroup.ofSeparation fun z hz =>
      (Metric.inseparable_iff.mpr
        (show dist z 0 = 0 by
          simpa only [dist_eq_norm, sub_zero] using hz)).eq
  exact hf.exists_lipschitzOnWith_of_isBounded (by linarith [hε.1])
    (hf.isBounded_image_ball_of_bddAbove f_upperbounded)

-- OPTLIB-0400; original statement including section assumptions.
theorem LocallyLipschitzOn_of_UpperBounded [T0Space X]{s : Set X}(hs : IsOpen s)
    (f_upperbounded : BddAbove (f '' s)) (f_convex : ConvexOn ℝ s f):
    LocallyLipschitzOn s f := by
  letI : NormedAddCommGroup X :=
    NormedAddCommGroup.ofSeparation fun z hz =>
      (Metric.inseparable_iff.mpr
        (show dist z 0 = 0 by
          simpa only [dist_eq_norm, sub_zero] using hz)).eq
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp
  · apply ((f_convex.continuousOn_tfae hs hsne).out 4 0).mp
    intro x hx
    exact BddAbove.isBoundedUnder (hs.mem_nhds hx) f_upperbounded
end Boundedness
section FiniteDimensional
variable {α : Type*} [NormedAddCommGroup α] [InnerProductSpace ℝ α]
    [finiteDim : FiniteDimensional ℝ α] {f : α → ℝ} {s : Set α}

-- OPTLIB-0401; original statement including section assumptions.
include finiteDim in
lemma LocallyUpperBounded (hs_convex : Convex ℝ s)(hs_isopen : IsOpen s)
    (hf : ConvexOn ℝ s f) : ∀ x ∈ s , ∃ t ∈ 𝓝[s] x ,Convex ℝ t ∧ IsOpen t ∧ BddAbove (f '' t) := by
  intro x hx
  have hc := hf.continuousOn hs_isopen
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.mp (hs_isopen.mem_nhds hx)
  have hclosed : Metric.closedBall x (R/2) ⊆ s :=
    (Metric.closedBall_subset_ball (by linarith)).trans hRs
  refine ⟨Metric.ball x (R/2),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by positivity)),
    convex_ball _ _, isOpen_ball, ?_⟩
  exact ((isCompact_closedBall x (R/2)).bddAbove_image
    (hc.mono hclosed)).mono (Set.image_mono Metric.ball_subset_closedBall)

-- OPTLIB-0402; original statement including section assumptions.
include finiteDim in
lemma LocallyLipschitz_of_LocallyUpperBounded (hs : IsOpen s)
    (h : ∀ x ∈ s , ∃ t ∈ 𝓝[s] x , Convex ℝ t ∧ IsOpen t ∧ BddAbove (f '' t))
    (hf : ConvexOn ℝ s f)
    : LocallyLipschitzOn s f := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp
  · apply ((hf.continuousOn_tfae hs hsne).out 4 0).mp
    intro x hx
    rcases h x hx with ⟨t, ht, hct, hot, hbt⟩
    rw [hs.nhdsWithin_eq hx] at ht
    exact BddAbove.isBoundedUnder ht hbt

-- OPTLIB-0403; original statement including section assumptions.
include finiteDim in
theorem FiniteDimensionalConvexFunctionsLocallyLipschitz
    (hs_convex : Convex ℝ s)(hs_isopen : IsOpen s)(hf : ConvexOn ℝ s f)
    : LocallyLipschitzOn s f :=by
  exact hf.locallyLipschitzOn hs_isopen

-- OPTLIB-0404; original statement including section assumptions.
include finiteDim in
theorem FiniteDimensionalConvexFunctionsContinous
    (hs_convex : Convex ℝ s)(hs_isopen : IsOpen s)(hf : ConvexOn ℝ s f)
    : ContinuousOn f s := by
  exact hf.continuousOn hs_isopen
end FiniteDimensional
end OptlibRecovery.FiniteConvex
