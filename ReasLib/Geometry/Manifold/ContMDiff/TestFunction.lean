/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ReasLib.Geometry.Manifold.ContMDiff.Extension
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Detecting continuous functions by smooth tests

Only the behavior of the measure on the open set matters. This allows the
ambient measure to be a single chart measure, which may vanish elsewhere
and may have infinite mass near the edge of the chart.
-/

open Set Function MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

variable {M : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} {U : Set M}

omit [T2Space M] in
/-- Multiplication by a compactly supported test localizes integrability. -/
theorem ContinuousOn.integrable_mul_of_tsupport_subset
    {f φ : M → ℝ} (hf : ContinuousOn f U) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) (hμ : μ (tsupport φ) < ⊤) :
    Integrable (fun x => f x * φ x) μ := by
  have ht := (hf.mono hs).mul hφ.continuousOn
  obtain ⟨C, hC⟩ := (show IsCompact (tsupport φ) from hc).exists_bound_of_continuousOn ht
  have hm := (isClosed_tsupport φ).measurableSet
  have hi := IntegrableOn.of_bound hμ (ht.aemeasurable hm).aestronglyMeasurable C
    ((ae_restrict_mem hm).mono hC)
  exact hi.integrable_of_forall_notMem_eq_zero fun x hx => by
    change f x * φ x = 0
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] {n : ℕ∞} [IsManifold I n M]

/-- Nonnegative smooth test functions separate continuous functions, for any
measure finite on compact subsets of the testing region and positive on its
nonempty open subsets. Smoothness up to order `n` suffices. -/
theorem ContinuousOn.eqOn_of_integral_mul_contMDiff_eq
    {f g : M → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U) (hU : IsOpen U)
    (hfin : ∀ K ⊆ U, IsCompact K → μ K < ⊤)
    (hpos : ∀ x ∈ U, ∀ V ∈ 𝓝 x, 0 < μ V)
    (htest : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) n φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∀ y, 0 ≤ φ y) →
      ∫ y, f y * φ y ∂μ = ∫ y, g y * φ y ∂μ) :
    EqOn f g U := by
  intro x hx
  have hlt {u v : M → ℝ} (hu : ContinuousOn u U) (hv : ContinuousOn v U)
      (huv : u x < v x)
      (he : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) n φ → HasCompactSupport φ →
        tsupport φ ⊆ U → (∀ y, 0 ≤ φ y) →
        ∫ y, u y * φ y ∂μ = ∫ y, v y * φ y ∂μ) : False := by
    have hxu := hU.mem_nhds hx
    have hlt' := (hu.continuousAt hxu).eventually_lt (hv.continuousAt hxu) huv
    obtain ⟨φ, _, hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp
      (inter_mem hxu (show {y | u y < v y} ∈ 𝓝 x from hlt'))
    have hs := hφ.trans inter_subset_left
    have hc := φ.hasCompactSupport
    have hm := hfin _ hs hc
    have hφs := φ.contMDiff_of_isManifold (n := n)
    have hi := hu.integrable_mul_of_tsupport_subset hφs.continuous hc hs hm
    have hj := hv.integrable_mul_of_tsupport_subset hφs.continuous hc hs hm
    have hn : 0 ≤ (fun y => v y * φ y) - (fun y => u y * φ y) := by
      intro y
      change 0 ≤ v y * φ y - u y * φ y
      by_cases hy : y ∈ tsupport φ
      · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hφ hy).2.le φ.nonneg)
      · simp only [image_eq_zero_of_notMem_tsupport hy, mul_zero, sub_self, le_rfl]
    have hp := (integral_pos_iff_support_of_nonneg hn (hj.sub hi)).mpr
      (hpos x hx _ (by
        filter_upwards [hlt', φ.eventuallyEq_one] with y hy hyφ
        change v y * φ y - u y * φ y ≠ 0
        rw [show φ y = 1 from hyφ, mul_one, mul_one]
        exact (sub_pos.mpr hy).ne'))
    simp only [Pi.sub_apply] at hp
    rw [integral_sub hj hi, he φ hφs hc hs (fun _ => φ.nonneg),
      sub_self] at hp
    exact lt_irrefl _ hp
  rcases lt_trichotomy (f x) (g x) with h | h | h
  · exact (hlt hf hg h htest).elim
  · exact h
  · exact (hlt hg hf h fun φ hφ hc hs hn => (htest φ hφ hc hs hn).symm).elim
