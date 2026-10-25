module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory
open scoped Topology

/-- The interval-integral primitive of an interval-integrable real function is continuous
on the closed interval and has derivative equal to the integrand at every interior
point where the integrand is continuous. -/
theorem intervalIntegral.continuousOn_primitive_and_hasDerivAt
    {a b : ℝ} {f : ℝ → ℝ}
    (hinteg : IntervalIntegrable f volume a b) :
    ContinuousOn (fun x => ∫ t in a..x, f t) (Set.Icc a b) ∧
      ∀ {c}, c ∈ Set.Ioo a b → ContinuousAt f c →
        HasDerivAt (fun x => ∫ t in a..x, f t) (f c) c := by
  have hint : IntegrableOn f (Set.uIcc a b) volume :=
    (intervalIntegrable_iff' (f := f) (μ := volume) (a := a) (b := b)).1 hinteg
  have hcont_u :
      ContinuousOn (fun x => ∫ t in a..x, f t) (Set.uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := f) hint
  have hcont :
      ContinuousOn (fun x => ∫ t in a..x, f t) (Set.Icc a b) :=
    hcont_u.mono Set.Icc_subset_uIcc
  refine ⟨hcont, ?_⟩
  intro c hc hcontc
  have hc' : c ∈ Set.uIcc a b := Set.mem_uIcc_of_le hc.1.le hc.2.le
  have hsub : Set.uIcc a c ⊆ Set.uIcc a b :=
    Set.uIcc_subset_uIcc_left hc'
  have hint_ac : IntervalIntegrable f volume a c := hinteg.mono_set hsub
  have hmem : Set.uIcc a b ∈ 𝓝 c := by
    have hab : a < b := lt_trans hc.1 hc.2
    simpa [Set.uIcc_of_lt hab] using (Icc_mem_nhds hc.1 hc.2)
  have hmeas : StronglyMeasurableAtFilter f (𝓝 c) := by
    refine AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem ?_ hmem
    exact hint.integrable.aestronglyMeasurable
  exact intervalIntegral.integral_hasDerivAt_right hint_ac hmeas hcontc
