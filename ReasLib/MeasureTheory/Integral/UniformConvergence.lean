/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Interval integration under uniform convergence

A uniform limit of Lebesgue interval-integrable real functions on a closed
interval is interval integrable, and its integral is the limit of the integrals.
In particular, if the ordinary partial sums of a series converge uniformly on
a nondegenerate closed interval, the series of termwise integrals sums in that
order to the integral of the limit.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 6.2.
-/

@[expose] public section

open scoped Topology Interval BigOperators

/-- A uniform limit on a nondegenerate closed real interval of Lebesgue interval-integrable
real-valued functions is Lebesgue interval integrable on that interval. -/
theorem IntervalIntegrable.of_tendstoUniformlyOn_Icc
    {a b : ℝ} (hab : a < b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) :
    IntervalIntegrable f (μ := MeasureTheory.volume) a b := by
  have h_ae_tendsto :
      ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.uIoc a b)),
        Filter.Tendsto (fun n => fseq n x) Filter.atTop (𝓝 (f x)) := by
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc ?_
    intro x hx
    apply h_unif.tendsto_at
    simpa [Set.uIcc_of_lt hab] using Set.uIoc_subset_uIcc hx
  have h_aesm :
      MeasureTheory.AEStronglyMeasurable f
        (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop)
      (f := fun n x => fseq n x) (g := f)
      (hf := fun n => (h_integrable n).def'.aestronglyMeasurable) h_ae_tendsto
  have h_eventually :
      ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.uIoc a b, ‖fseq n x - f x‖ ≤ (1 : ℝ) := by
    refine ((Metric.tendstoUniformlyOn_iff).1 h_unif 1 (by norm_num)).mono ?_
    intro n hn x hx
    have hx' : x ∈ Set.Icc a b := by
      simpa [Set.uIcc_of_lt hab] using Set.uIoc_subset_uIcc hx
    exact le_of_lt (by simpa [dist_eq_norm, norm_sub_rev] using hn x hx')
  rcases (Filter.eventually_atTop.mp h_eventually) with ⟨N, hN⟩
  have hN' : ∀ x ∈ Set.uIoc a b, ‖fseq N x - f x‖ ≤ (1 : ℝ) := by
    intro x hx
    exact hN N (le_rfl) x hx
  have hbound : ∀ x ∈ Set.uIoc a b, ‖f x‖ ≤ ‖fseq N x‖ + 1 := by
    intro x hx
    have hdiff : ‖fseq N x - f x‖ ≤ (1 : ℝ) := hN' x hx
    have hdiff' : ‖f x - fseq N x‖ ≤ (1 : ℝ) := by
      simpa [norm_sub_rev] using hdiff
    have htriangle : ‖f x‖ ≤ ‖f x - fseq N x‖ + ‖fseq N x‖ := by
      have h := norm_add_le (f x - fseq N x) (fseq N x)
      simpa [sub_add_cancel] using h
    have hsum : ‖f x - fseq N x‖ + ‖fseq N x‖ ≤ (1 : ℝ) + ‖fseq N x‖ :=
      add_le_add_left hdiff' _
    calc
      ‖f x‖ ≤ ‖f x - fseq N x‖ + ‖fseq N x‖ := htriangle
      _ ≤ (1 : ℝ) + ‖fseq N x‖ := hsum
      _ = ‖fseq N x‖ + 1 := by simp [add_comm]
  have hbound_ae :
      ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.uIoc a b)),
        ‖f x‖ ≤ ‖fseq N x‖ + 1 :=
    MeasureTheory.ae_restrict_of_forall_mem (μ := MeasureTheory.volume) (s := Set.uIoc a b)
      measurableSet_uIoc hbound
  have h_intN :
      MeasureTheory.Integrable (fseq N)
        (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    (h_integrable N).def'
  have h_int_norm :
      MeasureTheory.Integrable (fun x => ‖fseq N x‖)
        (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    h_intN.norm
  have h_vol_ne_top : MeasureTheory.volume (Set.uIoc a b) ≠ ⊤ := by
    have hlt : MeasureTheory.volume (Set.uIoc a b) < ⊤ := by
      have hle : a ≤ b := le_of_lt hab
      simp [Set.uIoc_of_le hle]
    exact ne_of_lt hlt
  have h_const :
      MeasureTheory.Integrable (fun _ => (1 : ℝ))
        (MeasureTheory.volume.restrict (Set.uIoc a b)) := by
    have h_const_on :
        MeasureTheory.IntegrableOn (fun _ => (1 : ℝ)) (Set.uIoc a b)
          (MeasureTheory.volume) :=
      MeasureTheory.integrableOn_const (μ := MeasureTheory.volume) (s := Set.uIoc a b)
        (C := (1 : ℝ)) h_vol_ne_top
    simpa [MeasureTheory.IntegrableOn] using h_const_on
  have h_dom :
      MeasureTheory.Integrable (fun x => ‖fseq N x‖ + 1)
        (MeasureTheory.volume.restrict (Set.uIoc a b)) := by
    simpa using! h_int_norm.add h_const
  have h_int_f :
      MeasureTheory.Integrable f (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    MeasureTheory.Integrable.mono' h_dom h_aesm hbound_ae
  have h_int_on :
      MeasureTheory.IntegrableOn f (Set.uIoc a b) (MeasureTheory.volume) :=
    h_int_f
  exact (intervalIntegrable_iff (μ := MeasureTheory.volume) (a := a) (b := b) (f := f)).2 h_int_on

/-- Uniform convergence on a nondegenerate closed real interval of Lebesgue interval-integrable
real-valued functions to an interval-integrable limit implies convergence of their interval
integrals to the interval integral of the limit. -/
theorem intervalIntegral.tendsto_integral_of_tendstoUniformlyOn_Icc
    {a b : ℝ} (hab : a < b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b))
    (hf_int : IntervalIntegrable f (μ := MeasureTheory.volume) a b) :
    Filter.Tendsto (fun n => ∫ x in a..b, fseq n x) Filter.atTop
      (𝓝 (∫ x in a..b, f x)) := by
  refine (Metric.tendsto_atTop.mpr ?_)
  intro ε hε
  have hpos : 0 < |b - a| := by
    have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    exact (abs_pos).2 hne
  set δ : ℝ := (ε / 2) / |b - a|
  have hδpos : 0 < δ := by
    have hε2 : 0 < ε / 2 := half_pos hε
    simpa [δ] using (div_pos hε2 hpos)
  have h_eventually :
      ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.uIoc a b, ‖fseq n x - f x‖ ≤ δ := by
    refine ((Metric.tendstoUniformlyOn_iff).1 h_unif δ hδpos).mono ?_
    intro n hn x hx
    have hx' : x ∈ Set.Icc a b := by
      simpa [Set.uIcc_of_lt hab] using Set.uIoc_subset_uIcc hx
    exact le_of_lt (by simpa [dist_eq_norm, norm_sub_rev] using hn x hx')
  rcases (Filter.eventually_atTop.mp h_eventually) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  have hbound_n : ∀ x ∈ Set.uIoc a b, ‖fseq n x - f x‖ ≤ δ := by
    intro x hx
    exact hN n hn x hx
  have h_norm_le :
      ‖∫ x in a..b, fseq n x - f x‖ ≤ δ * |b - a| := by
    simpa using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (f := fun x => fseq n x - f x) hbound_n)
  have hsub :
      ∫ x in a..b, fseq n x - f x =
        (∫ x in a..b, fseq n x) - (∫ x in a..b, f x) := by
    simpa using
      (intervalIntegral.integral_sub (μ := MeasureTheory.volume) (a := a) (b := b)
        (f := fseq n) (g := f) (hf := h_integrable n) (hg := hf_int))
  have hdist_le :
      dist (∫ x in a..b, fseq n x) (∫ x in a..b, f x) ≤ δ * |b - a| := by
    calc
      dist (∫ x in a..b, fseq n x) (∫ x in a..b, f x)
          = ‖(∫ x in a..b, fseq n x) - (∫ x in a..b, f x)‖ := by
              simp [dist_eq_norm]
      _ = ‖∫ x in a..b, fseq n x - f x‖ := by
              simp [hsub]
      _ ≤ δ * |b - a| := h_norm_le
  have hmul : δ * |b - a| = ε / 2 := by
    dsimp [δ]
    calc
      (ε / 2) / |b - a| * |b - a| = (ε / 2) * |b - a| / |b - a| := by
        simp [div_mul_eq_mul_div]
      _ = ε / 2 := by
        have hne : |b - a| ≠ 0 := ne_of_gt hpos
        simpa using (mul_div_cancel_right₀ (ε / 2) hne)
  have hdist_le' :
      dist (∫ x in a..b, fseq n x) (∫ x in a..b, f x) ≤ ε / 2 := by
    simpa [hmul] using hdist_le
  have hdist_lt :
      dist (∫ x in a..b, fseq n x) (∫ x in a..b, f x) < ε := by
    exact lt_of_le_of_lt hdist_le' (half_lt_self hε)
  simpa using hdist_lt

/-- A uniform limit on a closed real interval of Lebesgue interval-integrable real-valued
functions is interval integrable, and its interval integral is the limit of their interval
integrals, including when the endpoints coincide. -/
theorem intervalIntegral.integrable_and_tendsto_integral_of_tendstoUniformlyOn_Icc
    {a b : ℝ} (_hab : a ≤ b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) :
    IntervalIntegrable f (μ := MeasureTheory.volume) a b ∧
      Filter.Tendsto (fun n => ∫ x in a..b, fseq n x) Filter.atTop
        (𝓝 (∫ x in a..b, f x)) := by
  rcases lt_or_eq_of_le _hab with hablt | hEq
  · have hf_int := IntervalIntegrable.of_tendstoUniformlyOn_Icc hablt h_integrable h_unif
    exact ⟨hf_int,
      intervalIntegral.tendsto_integral_of_tendstoUniformlyOn_Icc
        hablt h_integrable h_unif hf_int⟩
  · subst hEq
    have hf_int :
        IntervalIntegrable f (μ := MeasureTheory.volume) a a := by
      simp [IntervalIntegrable]
    have htend :
        Filter.Tendsto (fun n => ∫ x in a..a, fseq n x) Filter.atTop
          (𝓝 (∫ x in a..a, f x)) := by
      simp
    exact And.intro hf_int htend

/-- If the range partial sums of a series of Lebesgue interval-integrable real-valued functions
converge uniformly on a nondegenerate closed interval, their limit is interval integrable and
the series of their interval integrals sums conditionally to its interval integral. -/
theorem intervalIntegral.integrable_and_hasSum_integral_of_tendstoUniformlyOn
    {a b : ℝ} (hab : a < b) {fseq : ℕ → ℝ → ℝ} {s : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif :
      TendstoUniformlyOn
        (fun n x => (Finset.range n).sum (fun i => fseq i x))
        s Filter.atTop (Set.Icc a b)) :
    IntervalIntegrable s (μ := MeasureTheory.volume) a b ∧
      HasSum (fun n => ∫ x in a..b, fseq n x) (∫ x in a..b, s x)
        (L := SummationFilter.conditional ℕ) := by
  set partials : ℕ → ℝ → ℝ := fun n x => (Finset.range n).sum (fun i => fseq i x)
  have hpartials_int :
      ∀ n, IntervalIntegrable (partials n) (μ := MeasureTheory.volume) a b := by
    intro n
    simpa [partials, Finset.sum_fn] using
      (IntervalIntegrable.sum (s := Finset.range n) (f := fseq) (fun i _ => h_integrable i))
  have h_unif' : TendstoUniformlyOn partials s Filter.atTop (Set.Icc a b) := by
    simpa [partials] using h_unif
  obtain ⟨hs_int, htend⟩ :=
    intervalIntegral.integrable_and_tendsto_integral_of_tendstoUniformlyOn_Icc
      hab.le hpartials_int h_unif'
  have hrewrite :
      ∀ n, (∫ x in a..b, partials n x) =
        (Finset.range n).sum (fun i => ∫ x in a..b, fseq i x) := by
    intro n
    simpa [partials] using
      (intervalIntegral.integral_finsetSum (s := Finset.range n) (f := fseq)
        (fun i _ => h_integrable i))
  have htend' :
      Filter.Tendsto
        (fun n => (Finset.range n).sum (fun i => ∫ x in a..b, fseq i x))
        Filter.atTop (𝓝 (∫ x in a..b, s x)) :=
    Filter.Tendsto.congr hrewrite htend
  refine ⟨hs_int, ?_⟩
  unfold HasSum
  rw [SummationFilter.conditional_filter_eq_map_range]
  exact Filter.tendsto_map' htend'
