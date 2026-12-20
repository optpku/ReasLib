/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Compactness.Parameter
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integrals of families with a common compact support -/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

variable {P X E : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {S : Set P} {K : Set X}
  [NormedAddCommGroup E] {f : P → X → E} {p : P}

/-- Every continuous slice with support in a fixed compact set is integrable. -/
theorem ContinuousOn.integrable_slice_of_compact_support
    (hf : ContinuousOn f.uncurry (S ×ˢ univ)) (hK : IsCompact K)
    (hs : ∀ q x, q ∈ S → x ∉ K → f q x = 0) (hp : p ∈ S) : Integrable (f p) μ :=
  (hf.comp_continuous (.prodMk_right p) (fun _ => ⟨hp, mem_univ _⟩)).integrable_of_hasCompactSupport
    (.intro hK (fun x hx => hs p x hp hx))

/-- Near a given parameter the whole family is bounded by one integrable function.
No compactness or local compactness of the parameter space is needed. -/
theorem ContinuousOn.exists_integrable_bound_of_compact_support
    (hf : ContinuousOn f.uncurry (S ×ˢ univ)) (hK : IsCompact K)
    (hs : ∀ q x, q ∈ S → x ∉ K → f q x = 0) (hp : p ∈ S) :
    ∃ b : X → ℝ, Integrable b μ ∧ ∀ᶠ q in 𝓝[S] p, ∀ x, ‖f q x‖ ≤ b x := by
  have hc : Continuous (f p) := hf.comp_continuous (.prodMk_right p) fun _ => ⟨hp, mem_univ _⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨K.indicator (fun _ => C + 1),
    (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_ne_top), ?_⟩
  have hb := hK.eventually_forall_mem_of_continuousWithinAt (fun q x => ‖f q x‖)
    (Iio (C + 1)) (S := S) (x₀ := p) (fun x hx => Iio_mem_nhds ((hC x hx).trans_lt (lt_add_one C)))
    (fun _ _ => (hf.norm _ ⟨hp, mem_univ _⟩).mono (prod_mono_right (subset_univ _)))
  filter_upwards [hb, self_mem_nhdsWithin] with q hq hqS x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact (show ‖f q x‖ < C + 1 from hq x hx).le
  · rw [indicator_of_notMem hx, hs q x hqS hx, norm_zero]

variable {F : P → X → ℝ≥0}

/-- Lower integrals of a jointly continuous nonnegative family with a fixed compact
support depend continuously on the parameter and are always finite. -/
theorem ContinuousOn.lintegral_of_compact_support
    (hF : ContinuousOn F.uncurry (S ×ˢ univ)) (hK : IsCompact K)
    (hs : ∀ q x, q ∈ S → x ∉ K → F q x = 0) :
    ContinuousOn (fun q => ∫⁻ x, F q x ∂μ) S ∧ ∀ q ∈ S, (∫⁻ x, F q x ∂μ) < ∞ := by
  have hc : ContinuousOn (fun p : P × X => (F p.1 p.2 : ℝ)) (S ×ˢ univ) :=
    NNReal.continuous_coe.comp_continuousOn hF
  have hz : ∀ q x, q ∈ S → x ∉ K → (F q x : ℝ) = 0 := fun q x hq hx => by simp [hs q x hq hx]
  have he (q) (hq : q ∈ S) := lintegral_coe_eq_integral (μ := μ) (F q)
    (ContinuousOn.integrable_slice_of_compact_support hc hK hz hq)
  refine ⟨(ENNReal.continuous_ofReal.comp_continuousOn
    (continuousOn_integral_of_compact_support hK hc hz)).congr he, ?_⟩
  exact fun q hq => (he q hq).trans_lt ENNReal.ofReal_lt_top

/-- Global version for a continuous family supported in a common compact set. -/
theorem continuous_lintegral_of_compact_support
    (hK : IsCompact K) (hF : Continuous F.uncurry) (hs : ∀ q x, F q x ≠ 0 → x ∈ K) :
    Continuous (fun q => ∫⁻ x, F q x ∂μ) ∧ ∀ q, (∫⁻ x, F q x ∂μ) < ∞ := by
  simpa only [continuousOn_univ, forall_mem_univ] using
    hF.continuousOn.lintegral_of_compact_support (S := univ) (μ := μ) hK
      (fun q x _ hx => by_contra (fun hn => hx (hs q x hn)))

end
