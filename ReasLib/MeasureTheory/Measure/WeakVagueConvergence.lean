module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

public import ReasLib.MeasureTheory.Measure.VagueConvergence
public import ReasLib.MeasureTheory.Measure.Tight

import ReasLib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Weak convergence from vague convergence

For finite measures on a locally compact Polish metric Borel space, weak
convergence is equivalent to vague convergence together with any of three
conditions. The total masses may converge to the limit mass, their limsup may
be at most the limit mass, or the entire sequence may be tight. Compactly
supported cutoffs connect mass convergence to tightness, and Prokhorov
compactness and uniqueness of vague limits recover weak convergence.
-/

public section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Topology

universe u

namespace MeasureTheory
namespace FiniteMeasure

section

variable {E : Type u} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
  [LocallyCompactSpace E] [PolishSpace E]

/-- Vague convergence to a finite measure together with convergence of the total masses. -/
@[expose] def vagueAndMassTendsto (μs : ℕ → FiniteMeasure E) (μ : FiniteMeasure E) : Prop :=
  radonMeasureVaguelyConvergesTo (fun n ↦ (μs n : Measure E)) (μ : Measure E) ∧
    Tendsto (fun n ↦ (μs n).mass) atTop (𝓝 μ.mass)

/-- Vague convergence with mass convergence is the conjunction of vague convergence of the
underlying measures and convergence of the nonnegative real total masses. -/
theorem vagueAndMassTendsto_iff (μs : ℕ → FiniteMeasure E) (μ : FiniteMeasure E) :
    vagueAndMassTendsto μs μ ↔
      radonMeasureVaguelyConvergesTo (fun n ↦ (μs n : Measure E)) (μ : Measure E) ∧
        Tendsto (fun n ↦ (μs n).mass) atTop (𝓝 μ.mass) :=
  Iff.rfl

/-- Vague convergence together with the extended nonnegative limsup of the total masses
bounded above by the total mass of the limit. -/
@[expose] def vagueAndMassLimsupLE (μs : ℕ → FiniteMeasure E) (μ : FiniteMeasure E) : Prop :=
  radonMeasureVaguelyConvergesTo (fun n ↦ (μs n : Measure E)) (μ : Measure E) ∧
    limsup (fun n ↦ (μs n : Measure E) Set.univ) atTop ≤ (μ : Measure E) Set.univ

/-- Vague convergence with upper mass control is the conjunction of vague convergence of the
underlying measures and the total-mass limsup inequality in the extended nonnegative reals. -/
theorem vagueAndMassLimsupLE_iff (μs : ℕ → FiniteMeasure E) (μ : FiniteMeasure E) :
    vagueAndMassLimsupLE μs μ ↔
      radonMeasureVaguelyConvergesTo (fun n ↦ (μs n : Measure E)) (μ : Measure E) ∧
        limsup (fun n ↦ (μs n : Measure E) Set.univ) atTop ≤ (μ : Measure E) Set.univ :=
  Iff.rfl

/-- Vague convergence to a finite measure together with tightness of the full sequence range. -/
@[expose] def vagueAndTight (μs : ℕ → FiniteMeasure E) (μ : FiniteMeasure E) : Prop :=
  radonMeasureVaguelyConvergesTo (fun n ↦ (μs n : Measure E)) (μ : Measure E) ∧
    IsTightMeasureSet (FiniteMeasure.toMeasure '' Set.range μs)

/-- Vague convergence with tightness is the conjunction of vague convergence of the underlying
measures and tightness of the family of all underlying measures in the sequence. -/
theorem vagueAndTight_iff (μs : ℕ → FiniteMeasure E) (μ : FiniteMeasure E) :
    vagueAndTight μs μ ↔
      radonMeasureVaguelyConvergesTo (fun n ↦ (μs n : Measure E)) (μ : Measure E) ∧
        IsTightMeasureSet (FiniteMeasure.toMeasure '' Set.range μs) :=
  Iff.rfl

/-- An eventually bounded sequence of nonnegative reals has an upper bound on all indices. -/
private lemma exists_forall_le_of_eventually_le {u : ℕ → NNReal} {b : NNReal}
    (h : ∀ᶠ n in atTop, u n ≤ b) :
    ∃ C : NNReal, ∀ n, u n ≤ C := by
  obtain ⟨C, hC⟩ := (Filter.isBoundedUnder_of_eventually_le h).bddAbove_range
  exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩

/-- For finite measures on a locally compact metric Borel space, vague convergence and an
upper bound by the limit mass on the extended nonnegative limsup imply total-mass convergence. -/
lemma vagueAndMassTendsto_of_vagueAndMassLimsupLE
    (μs : ℕ → FiniteMeasure E) (μ : FiniteMeasure E)
    (h : vagueAndMassLimsupLE μs μ) :
    vagueAndMassTendsto μs μ := by
  rcases h with ⟨hvague, hUpper⟩
  have hEventuallyMass :
      ∀ᶠ n in atTop, (μs n : Measure E) Set.univ < (μ : Measure E) Set.univ + 1 := by
    -- Proof comment: the limsup bound gives an eventual finite upper control on the total masses.
    refine Filter.eventually_lt_of_limsup_lt ?_
    exact lt_of_le_of_lt hUpper <|
      ENNReal.lt_add_right (measure_ne_top (μ : Measure E) Set.univ) one_ne_zero
  have hEventuallyMassNN :
      ∀ᶠ n in atTop, (μs n).mass ≤ μ.mass + 1 := by
    -- Proof comment: rewrite the eventual `Measure`-level bound through the finite-measure mass
    -- API before extracting one global `NNReal` bound.
    filter_upwards [hEventuallyMass] with n hn
    exact ENNReal.coe_le_coe.mp (by simpa [FiniteMeasure.ennreal_mass] using hn.le)
  obtain ⟨C, hC⟩ :=
    exists_forall_le_of_eventually_le (u := fun n ↦ (μs n).mass) (b := μ.mass + 1)
      hEventuallyMassNN
  have hBound : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ (μs n).mass) :=
    Filter.isBoundedUnder_of ⟨C, hC⟩
  have hLowerENNReal :
      (μ : Measure E) Set.univ ≤ liminf (fun n ↦ (μs n : Measure E) Set.univ) atTop :=
    measure_univ_le_liminf_of_vaguely_converges hvague
  have hLower :
      μ.mass ≤ liminf (fun n ↦ (μs n).mass) atTop := by
    have hAux :
        ENNReal.ofNNReal (liminf (fun n ↦ (μs n).mass) atTop) =
          liminf (ENNReal.ofNNReal ∘ fun n ↦ (μs n).mass) atTop := by
      -- Proof comment: the global mass bound lets `ENNReal.ofNNReal` commute with the liminf.
      simpa [Function.comp_apply] using
        Monotone.map_liminf_of_continuousAt (F := atTop) ENNReal.coe_mono
          (fun n ↦ (μs n).mass) ENNReal.continuous_coe.continuousAt
          (isCoboundedUnder_ge_of_le atTop hC) ⟨0, by simp⟩
    have hMassFun :
        (fun n ↦ (μs n : Measure E) Set.univ) =
          ENNReal.ofNNReal ∘ fun n ↦ (μs n).mass := by
      funext n
      simp [FiniteMeasure.ennreal_mass, Function.comp_apply]
    have hLower' :
        ENNReal.ofNNReal μ.mass ≤
          liminf (ENNReal.ofNNReal ∘ fun n ↦ (μs n).mass) atTop := by
      simpa [hMassFun, Function.comp_apply] using hLowerENNReal
    have hLower'' :
        ENNReal.ofNNReal μ.mass ≤
          ENNReal.ofNNReal (liminf (fun n ↦ (μs n).mass) atTop) := by
      simpa [hAux] using hLower'
    exact ENNReal.coe_le_coe.mp hLower''
  have hUpperNN :
      limsup (fun n ↦ (μs n).mass) atTop ≤ μ.mass := by
    have hAux :
        ENNReal.ofNNReal (limsup (fun n ↦ (μs n).mass) atTop) =
          limsup (ENNReal.ofNNReal ∘ fun n ↦ (μs n).mass) atTop := by
      -- Proof comment: the same global bound transports the limsup comparison back to `NNReal`.
      simpa [Function.comp_apply] using
        Monotone.map_limsup_of_continuousAt (F := atTop) ENNReal.coe_mono
          (fun n ↦ (μs n).mass) ENNReal.continuous_coe.continuousAt hBound ⟨0, by simp⟩
    have hMassFun :
        (fun n ↦ (μs n : Measure E) Set.univ) =
          ENNReal.ofNNReal ∘ fun n ↦ (μs n).mass := by
      funext n
      simp [FiniteMeasure.ennreal_mass, Function.comp_apply]
    have hUpper' :
        ENNReal.ofNNReal (limsup (fun n ↦ (μs n).mass) atTop) ≤ ENNReal.ofNNReal μ.mass := by
      have hUpper'' :
          limsup (ENNReal.ofNNReal ∘ fun n ↦ (μs n).mass) atTop ≤ ENNReal.ofNNReal μ.mass := by
        simpa [hMassFun, Function.comp_apply] using hUpper
      simpa [hAux] using hUpper''
    exact ENNReal.coe_le_coe.mp hUpper'
  -- Proof comment: squeeze the total masses between the liminf lower bound from vague
  -- convergence and the assumed limsup upper bound.
  exact ⟨hvague, massTendstoOfLiminfLimsup hBound hLower hUpperNN⟩

/-- For a finite measure, subtracting the integral of a compactly supported cutoff valued in
`[0, 1]` from the total mass gives a real quantity between the masses of `Kᶜ` and `Lᶜ` when
the cutoff vanishes off the measurable set `K` and equals `1` on the measurable set `L`. -/
lemma measureReal_compl_le_mass_sub_integral
    {ν : FiniteMeasure E} {L K : Set E} {g : C_c(E, ℝ)}
    (hL_meas : MeasurableSet L) (hK_meas : MeasurableSet K)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_le_one : ∀ x, g x ≤ 1)
    (hL_one : ∀ x ∈ L, g x = 1) (hK_zero : ∀ x ∉ K, g x = 0) :
    ((ν : Measure E).real Kᶜ) ≤ (ν.mass : ℝ) - ∫ x, g x ∂(ν : Measure E) ∧
      (ν.mass : ℝ) - ∫ x, g x ∂(ν : Measure E) ≤ ((ν : Measure E).real Lᶜ) := by
  have hg_int : Integrable g (ν : Measure E) :=
    g.1.continuous.integrable_of_hasCompactSupport g.2
  have hOneSub_int : Integrable (fun x : E ↦ 1 - g x) (ν : Measure E) :=
    (integrable_const (1 : ℝ)).sub hg_int
  have hDiff :
      (ν.mass : ℝ) - ∫ x, g x ∂(ν : Measure E) =
        ∫ x, (1 - g x) ∂(ν : Measure E) := by
    -- Proof comment: rewrite the lost mass against the cutoff as the integral of `1 - g`.
    calc
      (ν.mass : ℝ) - ∫ x, g x ∂(ν : Measure E)
          = ((ν : Measure E).real Set.univ) - ∫ x, g x ∂(ν : Measure E) := by
              simp [FiniteMeasure.measureReal_eq_coe_coeFn, FiniteMeasure.mass]
      _ = ∫ x, (1 - g x) ∂(ν : Measure E) := by
            rw [integral_sub (integrable_const (1 : ℝ)) hg_int, integral_const]
            simp [smul_eq_mul]
  have hKc_int :
      Integrable (Kᶜ.indicator fun _ : E ↦ (1 : ℝ)) (ν : Measure E) := by
    exact (integrable_indicator_iff hK_meas.compl).2 (integrable_const (1 : ℝ)).integrableOn
  have hLc_int :
      Integrable (Lᶜ.indicator fun _ : E ↦ (1 : ℝ)) (ν : Measure E) := by
    exact (integrable_indicator_iff hL_meas.compl).2 (integrable_const (1 : ℝ)).integrableOn
  have hLower_int :
      ∫ x, Kᶜ.indicator (fun _ : E ↦ (1 : ℝ)) x ∂(ν : Measure E) ≤
        ∫ x, (1 - g x) ∂(ν : Measure E) := by
    -- Proof comment: outside `K`, the cutoff vanishes, so `1 - g` dominates `1_{Kᶜ}`.
    refine integral_mono hKc_int hOneSub_int ?_
    intro x
    by_cases hx : x ∈ Kᶜ
    · have hg0 : g x = 0 := hK_zero x hx
      simp [hx, hg0]
    · have hnonneg : 0 ≤ 1 - g x := sub_nonneg.mpr (hg_le_one x)
      simp [hx, hnonneg]
  have hUpper_int :
      ∫ x, (1 - g x) ∂(ν : Measure E) ≤
        ∫ x, Lᶜ.indicator (fun _ : E ↦ (1 : ℝ)) x ∂(ν : Measure E) := by
    -- Proof comment: on `L`, the cutoff is already `1`, so `1 - g` is supported inside `Lᶜ`.
    refine integral_mono hOneSub_int hLc_int ?_
    intro x
    by_cases hx : x ∈ L
    · have hg1 : g x = 1 := hL_one x hx
      simp [hx, hg1]
    · have hle : 1 - g x ≤ 1 := by
        linarith [hg_nonneg x]
      simp [hx, hle]
  constructor
  · -- Proof comment: identify the lower comparison with the real mass of `Kᶜ`.
    rw [hDiff]
    rw [(integral_indicator_one hK_meas.compl).symm]
    exact hLower_int
  · -- Proof comment: identify the upper comparison with the real mass of `Lᶜ`.
    rw [hDiff]
    rw [(integral_indicator_one hL_meas.compl).symm]
    exact hUpper_int

/-- For finite measures on a locally compact Polish metric Borel space, vague convergence
and convergence of the total masses imply tightness of the entire sequence. -/
lemma vagueAndTight_of_vagueAndMassTendsto
    (μs : ℕ → FiniteMeasure E) (μ : FiniteMeasure E)
    (h : vagueAndMassTendsto μs μ) :
    vagueAndTight μs μ := by
  rcases h with ⟨hVague, hMass⟩
  refine ⟨hVague, ?_⟩
  rw [FiniteMeasure.tight_family_iff_forall_exists_isCompact_measure_compl_lt]
  intro ε hε
  have hε_half : 0 < ε / 2 := by positivity
  have hμtight : IsTightMeasureSet ({(μ : Measure E)} : Set (Measure E)) :=
    isTightMeasureSet_singleton
  obtain ⟨L, hLcompact, hLsmall⟩ :=
    (MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hμtight)
      (ENNReal.ofReal (ε / 2)) (by positivity)
  have hμLsmall :
      (μ : Measure E) Lᶜ ≤ ENNReal.ofReal (ε / 2) := hLsmall _ (by simp)
  obtain ⟨V, hVOpen, hLV, -, hVClosureCompact⟩ :=
    exists_open_between_and_isCompact_closure hLcompact isOpen_univ (subset_univ L)
  obtain ⟨δ, hδ, hThick⟩ := hLcompact.exists_thickening_subset_open hVOpen hLV
  obtain ⟨g, hg_eq⟩ :=
    compactlySupportedThickenedIndicator (K := L) (V := V) hδ hThick hVClosureCompact
  have hg_nonneg : ∀ x, 0 ≤ g x := by
    intro x
    rw [hg_eq]
    exact_mod_cast (show (0 : NNReal) ≤ thickenedIndicator hδ L x from bot_le)
  have hg_le_one : ∀ x, g x ≤ 1 := by
    intro x
    rw [hg_eq]
    exact_mod_cast (thickenedIndicator_le_one hδ L x)
  have hg_one : ∀ x ∈ L, g x = 1 := by
    intro x hx
    rw [hg_eq]
    exact congrArg (fun t : NNReal ↦ (t : ℝ)) (thickenedIndicator_one hδ L hx)
  have hg_zero : ∀ x ∉ closure V, g x = 0 := by
    intro x hx
    rw [hg_eq]
    have hx_not_V : x ∉ V := fun hxV ↦ hx (subset_closure hxV)
    have hx_not_thick : x ∉ Metric.thickening δ L := by
      intro hx_thick
      exact hx_not_V (hThick hx_thick)
    exact congrArg (fun t : NNReal ↦ (t : ℝ)) (thickenedIndicator_zero hδ L hx_not_thick)
  have hEscapeUpperμ :
      (μ.mass : ℝ) - ∫ x, g x ∂(μ : Measure E) ≤ ((μ : Measure E).real Lᶜ) :=
    (measureReal_compl_le_mass_sub_integral (ν := μ) (L := L) (K := closure V)
      hLcompact.measurableSet hVClosureCompact.measurableSet
      hg_nonneg hg_le_one hg_one hg_zero).2
  have hμLsmall_real : ((μ : Measure E).real Lᶜ) ≤ ε / 2 := by
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hμLsmall
  have hLimit_lt :
      (μ.mass : ℝ) - ∫ x, g x ∂(μ : Measure E) < ε := by
    linarith
  have hIntTendsto :
      Tendsto (fun n ↦ ∫ x, g x ∂(μs n : Measure E)) atTop
        (𝓝 (∫ x, g x ∂(μ : Measure E))) := by
    rw [radonMeasureVaguelyConvergesTo_iff] at hVague
    exact hVague.2.2 g
  have hDiffTendsto :
      Tendsto (fun n ↦ (μs n).mass - ∫ x, g x ∂(μs n : Measure E)) atTop
        (𝓝 ((μ.mass : ℝ) - ∫ x, g x ∂(μ : Measure E))) := by
    -- Proof comment: combine mass convergence and vague convergence of the single cutoff test.
    exact ((NNReal.tendsto_coe.2 hMass).sub hIntTendsto)
  have hTail :
      ∀ᶠ n in atTop, ((μs n : Measure E).real (closure V)ᶜ) < ε := by
    filter_upwards [hDiffTendsto (Iio_mem_nhds hLimit_lt)] with n hn
    exact lt_of_le_of_lt
      (measureReal_compl_le_mass_sub_integral (ν := μs n) (L := L) (K := closure V)
        hLcompact.measurableSet hVClosureCompact.measurableSet
        hg_nonneg hg_le_one hg_one hg_zero).1
      hn
  rw [Filter.eventually_atTop] at hTail
  rcases hTail with ⟨N, hTail⟩
  let S : Set (FiniteMeasure E) := Set.range fun m : Fin N ↦ μs m
  have hSfinite : S.Finite := Set.finite_range _
  have hPrefixTight :
      IsTightMeasureSet (((↑) : FiniteMeasure E → Measure E) '' S) :=
    FiniteMeasure.isTightMeasureSet_of_finite hSfinite
  obtain ⟨K₀, hK₀compact, hK₀bound⟩ :=
    (FiniteMeasure.tight_family_iff_forall_exists_isCompact_measure_compl_lt S).1
      hPrefixTight ε hε
  refine ⟨K₀ ∪ closure V, hK₀compact.union hVClosureCompact, ?_⟩
  intro ν hν
  rcases hν with ⟨n, rfl⟩
  by_cases hn : n < N
  · have hmemS : μs n ∈ S := ⟨⟨n, hn⟩, rfl⟩
    exact lt_of_le_of_lt
      (measure_mono (compl_subset_compl.mpr (subset_union_left : K₀ ⊆ K₀ ∪ closure V)))
      (hK₀bound _ hmemS)
  · have hTailENN : (μs n : Measure E) (closure V)ᶜ < ENNReal.ofReal ε := by
      let εnn : NNReal := ⟨ε, hε.le⟩
      have hTailReal : (((μs n) (closure V)ᶜ : NNReal) : ℝ) < ε := by
        simpa [FiniteMeasure.measureReal_eq_coe_coeFn] using hTail n (Nat.le_of_not_gt hn)
      have hTailNN : ((μs n) (closure V)ᶜ : NNReal) < εnn := by
        exact NNReal.coe_lt_coe.mp hTailReal
      have hTailENN' : (((μs n) (closure V)ᶜ : NNReal) : ℝ≥0∞) < (εnn : ℝ≥0∞) := by
        exact_mod_cast hTailNN
      rw [ENNReal.ofReal_eq_coe_nnreal hε.le, ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact hTailENN'
    exact lt_of_le_of_lt
      (measure_mono (compl_subset_compl.mpr (subset_union_right : closure V ⊆ K₀ ∪ closure V)))
      hTailENN

/-- For finite measures on a locally compact Polish metric Borel space, vague convergence
and tightness give a common upper bound of at least one for the masses of the limit and
every term of the sequence. -/
lemma exists_mass_bound_of_vagueAndTight
    (μs : ℕ → FiniteMeasure E) (μ : FiniteMeasure E)
    (h : vagueAndTight μs μ) :
    ∃ C : NNReal, 1 ≤ C ∧ μ.mass ≤ C ∧ ∀ n, (μs n).mass ≤ C := by
  rcases h with ⟨hVague, hTight⟩
  obtain ⟨K, hKcompact, hKsmall⟩ :=
    (FiniteMeasure.tight_family_iff_forall_exists_isCompact_measure_compl_lt
      (Set.range μs)).1 hTight 1 zero_lt_one
  obtain ⟨V, hVOpen, hKV, -, hVClosureCompact⟩ :=
    exists_open_between_and_isCompact_closure hKcompact isOpen_univ (subset_univ K)
  obtain ⟨δ, hδ, hThick⟩ := hKcompact.exists_thickening_subset_open hVOpen hKV
  obtain ⟨g, hg_eq⟩ :=
    compactlySupportedThickenedIndicator (K := K) (V := V) hδ hThick hVClosureCompact
  have hg_nonneg : ∀ x, 0 ≤ g x := by
    intro x
    rw [hg_eq]
    exact_mod_cast (show (0 : NNReal) ≤ thickenedIndicator hδ K x from bot_le)
  have hg_le_one : ∀ x, g x ≤ 1 := by
    intro x
    rw [hg_eq]
    exact_mod_cast (thickenedIndicator_le_one hδ K x)
  have hg_one : ∀ x ∈ K, g x = 1 := by
    intro x hx
    rw [hg_eq]
    exact congrArg (fun t : NNReal ↦ (t : ℝ)) (thickenedIndicator_one hδ K hx)
  have hg_zero : ∀ x ∉ closure V, g x = 0 := by
    intro x hx
    rw [hg_eq]
    have hx_not_V : x ∉ V := fun hxV ↦ hx (subset_closure hxV)
    have hx_not_thick : x ∉ Metric.thickening δ K := by
      intro hx_thick
      exact hx_not_V (hThick hx_thick)
    exact congrArg (fun t : NNReal ↦ (t : ℝ)) (thickenedIndicator_zero hδ K hx_not_thick)
  have hIntTendsto :
      Tendsto (fun n ↦ ∫ x, g x ∂(μs n : Measure E)) atTop
        (𝓝 (∫ x, g x ∂(μ : Measure E))) := by
    rw [radonMeasureVaguelyConvergesTo_iff] at hVague
    exact hVague.2.2 g
  have hIntegralNonneg :
      0 ≤ ∫ x, g x ∂(μ : Measure E) := by
    refine integral_nonneg ?_
    intro x
    exact hg_nonneg x
  have hMassEventually :
      ∀ᶠ n in atTop, (μs n).mass ≤ Real.toNNReal (∫ x, g x ∂(μ : Measure E) + 2) := by
    have hIntEventually :
        ∀ᶠ n in atTop, ∫ x, g x ∂(μs n : Measure E) <
          ∫ x, g x ∂(μ : Measure E) + 1 := by
      exact hIntTendsto (Iio_mem_nhds (by linarith))
    filter_upwards [hIntEventually] with n hn
    have hEscapeReal :
        ((μs n : Measure E).real Kᶜ) < 1 := by
      have hKsmall' : (μs n : Measure E) Kᶜ < ENNReal.ofReal 1 := by
        simpa using hKsmall (μs n) ⟨n, rfl⟩
      rw [FiniteMeasure.measureReal_eq_coe_coeFn]
      exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top (μs n : Measure E) Kᶜ)).1 hKsmall'
    have hMassReal :
        ((μs n).mass : ℝ) <
          ∫ x, g x ∂(μ : Measure E) + 2 := by
      have hEscapeUpper :
          ((μs n).mass : ℝ) - ∫ x, g x ∂(μs n : Measure E) ≤
            ((μs n : Measure E).real Kᶜ) :=
        (measureReal_compl_le_mass_sub_integral (ν := μs n) (L := K) (K := closure V)
          hKcompact.measurableSet hVClosureCompact.measurableSet
          hg_nonneg hg_le_one hg_one hg_zero).2
      linarith
    have hBoundNonneg : 0 ≤ ∫ x, g x ∂(μ : Measure E) + 2 := by
      linarith
    have hBoundReal :
        ((μs n).mass : ℝ) ≤ (Real.toNNReal (∫ x, g x ∂(μ : Measure E) + 2) : ℝ) := by
      simpa [Real.toNNReal_of_nonneg hBoundNonneg] using hMassReal.le
    exact NNReal.coe_le_coe.mp hBoundReal
  obtain ⟨C₀, hC₀⟩ :=
    exists_forall_le_of_eventually_le
      (u := fun n ↦ (μs n).mass)
      (b := Real.toNNReal (∫ x, g x ∂(μ : Measure E) + 2))
      hMassEventually
  let C : NNReal := max 1 (max μ.mass C₀)
  refine ⟨C, le_max_left _ _, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · intro n
    exact le_trans (hC₀ n) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- For finite measures on a locally compact Polish metric Borel space, vague convergence
and tightness imply weak convergence given a common mass bound of at least one for
the limit and every term of the sequence. -/
lemma tendsto_of_vague_and_tight_of_mass_bound
    (μs : ℕ → FiniteMeasure E) (μ : FiniteMeasure E)
    (hVague : radonMeasureVaguelyConvergesTo (fun n ↦ (μs n : Measure E)) (μ : Measure E))
    (hTight : IsTightMeasureSet (FiniteMeasure.toMeasure '' Set.range μs))
    {C : NNReal} (hC_ge_one : 1 ≤ C) (hμ_le_C : μ.mass ≤ C) (hμs_le_C : ∀ n, (μs n).mass ≤ C) :
    Tendsto μs atTop (𝓝 μ) := by
  let νs : ℕ → FiniteMeasure E := fun n ↦ C⁻¹ • μs n
  let ν : FiniteMeasure E := C⁻¹ • μ
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge_one
  have hC_ne_zero : C ≠ 0 := ne_of_gt hC_pos
  have hCinv_le_one : ((C⁻¹ : NNReal) : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast (inv_le_one_of_one_le₀ hC_ge_one : C⁻¹ ≤ (1 : NNReal))
  have hScaledMass_le_one :
      ∀ {η : FiniteMeasure E}, η.mass ≤ C → (C⁻¹ • η).mass ≤ 1 := by
    intro η hη
    apply ENNReal.coe_le_coe.mp
    calc
      (((C⁻¹ • η).mass : NNReal) : ℝ≥0∞)
          = ((C⁻¹ : NNReal) : ℝ≥0∞) * (η.mass : ℝ≥0∞) := by
              simp [FiniteMeasure.ennreal_mass, Measure.smul_apply]
      _ ≤ ((C⁻¹ : NNReal) : ℝ≥0∞) * C := by
            exact_mod_cast mul_le_mul_right hη (C⁻¹ : NNReal)
      _ = (((C : ℝ≥0∞))⁻¹ * (C : ℝ≥0∞)) := by
            rw [ENNReal.coe_inv hC_ne_zero]
      _ = 1 := by
            exact ENNReal.inv_mul_cancel
              (by simpa using hC_ne_zero)
              (by simp : ((C : ℝ≥0∞)) ≠ ∞)
  have hν_mass : ν.mass ≤ 1 := by
    simpa [ν] using hScaledMass_le_one hμ_le_C
  have hνs_mass : ∀ n, (νs n).mass ≤ 1 := by
    intro n
    simpa [νs] using hScaledMass_le_one (hμs_le_C n)
  have hνTight :
      IsTightMeasureSet (FiniteMeasure.toMeasure '' Set.range νs) := by
    rw [FiniteMeasure.tight_family_iff_forall_exists_isCompact_measure_compl_lt]
    intro ε hε
    obtain ⟨K, hKcompact, hKbound⟩ :=
      (FiniteMeasure.tight_family_iff_forall_exists_isCompact_measure_compl_lt
        (Set.range μs)).1 hTight ε hε
    refine ⟨K, hKcompact, ?_⟩
    intro η hη
    rcases hη with ⟨n, rfl⟩
    calc
      ((νs n : FiniteMeasure E) : Measure E) Kᶜ
          = ((C⁻¹ : NNReal) : ℝ≥0∞) * (μs n : Measure E) Kᶜ := by
              simp [νs, FiniteMeasure.toMeasure_smul, Measure.smul_apply]
      _ ≤ 1 * (μs n : Measure E) Kᶜ := by gcongr
      _ = (μs n : Measure E) Kᶜ := by simp
      _ < ENNReal.ofReal ε := hKbound _ ⟨n, rfl⟩
  have hνVague :
      radonMeasureVaguelyConvergesTo (fun n ↦ (νs n : Measure E)) (ν : Measure E) := by
    simpa [νs, ν] using
      radonMeasureVaguelyConvergesTo_nnreal_smul C⁻¹ hVague
  have hνTendsto : Tendsto νs atTop (𝓝 ν) := by
    obtain ⟨u, -, hu_pos, hu_lim⟩ :
        ∃ u : ℕ → ℝ≥0, StrictAnti u ∧ (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) :=
      exists_seq_strictAnti_tendsto 0
    have hControls (n : ℕ) :
        ∃ K : Set E, IsCompact K ∧ ∀ m, νs m Kᶜ ≤ u n := by
      obtain ⟨K, hK, hK_bound⟩ :=
        isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hνTight (u n)
          (by exact_mod_cast hu_pos n)
      refine ⟨K, hK, fun m ↦ ENNReal.coe_le_coe.mp ?_⟩
      rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact hK_bound _ ⟨νs m, ⟨m, rfl⟩, rfl⟩
    choose K hK hK_bound using hControls
    have hCompact :=
      isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le 1 hu_lim hK
        (Or.inl (inferInstance : NormalSpace E))
    refine hCompact.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun m ↦ ⟨hνs_mass m, fun n ↦ hK_bound n m⟩) ?_
    intro η _ hη
    have hVagueData := (radonMeasureVaguelyConvergesTo_iff _ _).mp hνVague
    have hIntegral_eq (g : C_c(E, ℝ)) :
        ∫ x, g x ∂(η : Measure E) = ∫ x, g x ∂(ν : Measure E) := by
      have hCluster :
          MapClusterPt (∫ x, g x ∂(η : Measure E)) atTop
            (fun n ↦ ∫ x, g x ∂(νs n : Measure E)) :=
        hη.continuousAt_comp
          (FiniteMeasure.continuous_integral_boundedContinuousFunction
            g.toBoundedContinuousFunction).continuousAt
      exact eq_of_nhds_neBot (ClusterPt.mono hCluster (hVagueData.2.2 g)).neBot
    have hηRadon := η.isRadonMeasure_of_polish
    have hηVague :
        radonMeasureVaguelyConvergesTo (fun _ ↦ (η : Measure E)) (η : Measure E) :=
      radonMeasureVaguelyConvergesTo_of_eventuallyEq_integral _ _ hηRadon
        (fun _ ↦ hηRadon) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    have hνVagueConst :
        radonMeasureVaguelyConvergesTo (fun _ ↦ (η : Measure E)) (ν : Measure E) :=
      radonMeasureVaguelyConvergesTo_of_eventuallyEq_integral _ _ hVagueData.1
        (fun _ ↦ hηRadon) (fun g ↦ Eventually.of_forall fun _ ↦ hIntegral_eq g)
    exact FiniteMeasure.toMeasure_injective
      (MeasureTheory.radonMeasureVaguelyConvergesTo.unique hηVague hνVagueConst)
  have hScaleCont : Continuous fun η : FiniteMeasure E ↦ C • η :=
    Continuous.smul (f := fun _ : FiniteMeasure E ↦ C) (g := id)
      continuous_const continuous_id
  have hRecover :
      Tendsto (fun n ↦ C • νs n) atTop (𝓝 (C • ν)) := by
    exact (hScaleCont.tendsto _).comp hνTendsto
  have hRecoverSeq : (fun n ↦ C • νs n) = μs := by
    funext n
    dsimp [νs]
    rw [smul_smul, mul_inv_cancel₀ hC_ne_zero, one_smul]
  have hRecoverLim : C • ν = μ := by
    dsimp [ν]
    rw [smul_smul, mul_inv_cancel₀ hC_ne_zero, one_smul]
  simpa [hRecoverSeq, hRecoverLim] using hRecover

/-- For a sequence of finite measures on a locally compact Polish metric Borel space, weak
convergence is equivalent to vague convergence together with convergence of total masses,
an upper bound by the limit mass on their extended nonnegative limsup, or tightness of the
entire sequence. -/
theorem tendsto_vague_mass_tight_tfae (μs : ℕ → FiniteMeasure E) (μ : FiniteMeasure E) :
    List.TFAE
      [ Tendsto μs atTop (𝓝 μ)
      , vagueAndMassTendsto μs μ
      , vagueAndMassLimsupLE μs μ
      , vagueAndTight μs μ
      ] := by
  -- The Portmanteau implications connect weak convergence to the mass conditions.
  -- Compact cutoff estimates give tightness, and Prokhorov compactness and uniqueness
  -- of vague limits recover weak convergence from tightness.
  tfae_have 1 → 2 := by
    exact weakImpliesVagueAndMass (μs := μs) (μ := μ)
  tfae_have 2 → 3 := by
    intro h
    exact ⟨h.1, by simpa [FiniteMeasure.ennreal_mass] using ((ENNReal.tendsto_coe).2 h.2).limsup_eq.le⟩
  tfae_have 3 → 2 := by
    exact vagueAndMassTendsto_of_vagueAndMassLimsupLE μs μ
  tfae_have 2 → 4 := by
    exact vagueAndTight_of_vagueAndMassTendsto μs μ
  tfae_have 4 → 1 := by
    intro h
    obtain ⟨C, hC_ge_one, hμ_le_C, hμs_le_C⟩ :=
      exists_mass_bound_of_vagueAndTight μs μ h
    exact tendsto_of_vague_and_tight_of_mass_bound μs μ h.1 h.2 hC_ge_one hμ_le_C hμs_le_C
  tfae_finish

end

end FiniteMeasure
end MeasureTheory
