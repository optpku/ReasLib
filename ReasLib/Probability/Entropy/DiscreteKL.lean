/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kullback–Leibler divergence on discrete spaces

For a probability mass function `p` and subprobability weights `q` that
are positive on its support, the divergence is the sum of the weighted
terms `q * klFun (p / q)`. On a finite alphabet, absolute continuity
allows the usual logarithmic ratio formula for probability laws. When
absolute continuity fails, some singleton has positive mass for the first
law and zero mass for the reference law.

The finite sum also yields convexity in the first law for mixtures of
laws that are absolutely continuous with respect to the reference law.
-/

public section

open InformationTheory MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

universe u

variable {E : Type u}

/-- If `q` is a subprobability mass function and positive on the support of `p`, each
logarithmic ratio term equals its KL remainder plus the mass difference `p e - q e`. -/
theorem PMF.logRatio_eq_klFun_add_sub (p : PMF E) (q : E → ENNReal)
    (hq : (∑' e : E, q e) ≤ 1) (hnozero : ∀ e ∈ p.support, q e ≠ 0) (e : E) :
    (p e).toReal * (Real.log (p e).toReal - Real.log (q e).toReal) =
      (q e).toReal * klFun (((p e : ENNReal) / q e).toReal) +
        (p e).toReal - (q e).toReal := by
  by_cases hp : p e = 0
  · -- Off the support of `p`, the identity collapses to the `klFun 0 = 1` case.
    simp [hp, klFun_zero]
  · -- On the support, positivity of both masses lets us rewrite through `log (p_e / q_e)`.
    have hq' : q e ≠ 0 := hnozero e ((PMF.mem_support_iff p e).2 hp)
    have hq_top : q e ≠ ⊤ :=
      ENNReal.ne_top_of_tsum_ne_top (ne_of_lt (hq.trans_lt ENNReal.one_lt_top)) e
    have hp_toReal : 0 < (p e).toReal := ENNReal.toReal_pos hp (p.apply_ne_top e)
    have hq_toReal : 0 < (q e).toReal := ENNReal.toReal_pos hq' hq_top
    rw [klFun_apply]
    rw [ENNReal.toReal_div, Real.log_div hp_toReal.ne' hq_toReal.ne']
    field_simp [hq_toReal.ne']
    ring

section

variable [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- On a discrete measurable space, if the subprobability weights `q` are positive on the
support of `p`, then `p.toMeasure` has density `p / q` with respect to counting measure
weighted by `q`. -/
theorem PMF.toMeasure_eq_withDensity_ratio (p : PMF E) (q : E → ENNReal)
    (hq : (∑' e : E, q e) ≤ 1) (hnozero : ∀ e ∈ p.support, q e ≠ 0) :
    let ν : Measure E := Measure.count.withDensity q
    p.toMeasure = ν.withDensity (fun e ↦ (p e : ENNReal) / q e) := by
  let ν : Measure E := Measure.count.withDensity q
  calc
    p.toMeasure = Measure.count.withDensity (fun e ↦ (p e : ENNReal)) := by
      -- Rewrite `p.toMeasure` itself as a weighted counting measure.
      refine Measure.ext fun s hs ↦ ?_
      rw [p.toMeasure_apply hs, withDensity_apply _ hs]
      rw [← lintegral_indicator hs (fun e ↦ (p e : ENNReal)), lintegral_count]
    _ = (Measure.count.withDensity q).withDensity (fun e ↦ (p e : ENNReal) / q e) := by
      -- Route correction: compose the counting measure with the density `q` first, then identify
      -- the remaining Radon-Nikodym factor pointwise as `p / q`.
      rw [← withDensity_mul (Measure.count : Measure E)]
      · refine withDensity_congr_ae ?_
        refine Filter.Eventually.of_forall ?_
        intro e
        by_cases hp : p e = 0
        · simp [hp]
        · have hq0 : q e ≠ 0 := hnozero e ((PMF.mem_support_iff p e).2 hp)
          have hq_top : q e ≠ ⊤ :=
            ENNReal.ne_top_of_tsum_ne_top (ne_of_lt (hq.trans_lt ENNReal.one_lt_top)) e
          have hmul : q e * (p e / q e) = p e := by
            calc
              q e * (p e / q e) = q e * (q e)⁻¹ * p e := by
                rw [ENNReal.div_eq_inv_mul, mul_assoc]
              _ = p e := by
                rw [ENNReal.mul_inv_cancel hq0 hq_top, one_mul]
          simpa [Pi.mul_apply] using hmul.symm
      · fun_prop
      · fun_prop
    _ = ν.withDensity (fun e ↦ (p e : ENNReal) / q e) := by
      rfl

/-- The KL divergence from `p.toMeasure` to counting measure weighted by subprobability
weights `q` is the sum of the weighted `klFun (p / q)` terms when `q` is positive on the
support of `p`. -/
theorem PMF.klDiv_eq_tsum_klFun (p : PMF E) (q : E → ENNReal)
    (hq : (∑' e : E, q e) ≤ 1) (hnozero : ∀ e ∈ p.support, q e ≠ 0) :
    let ν : Measure E := Measure.count.withDensity q
    klDiv p.toMeasure ν =
      ∑' e : E, ENNReal.ofReal ((q e).toReal * klFun (((p e : ENNReal) / q e).toReal)) := by
  let ν : Measure E := Measure.count.withDensity q
  -- Local instance justification (proof-local temporary data): the KL lemmas require finiteness of this particular weighted counting measure, supplied by the subprobability mass bound.
  letI : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    change (Measure.count.withDensity q) Set.univ < (⊤ : ENNReal)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
    exact lt_of_le_of_lt hq ENNReal.one_lt_top
  have hpν : p.toMeasure ≪ ν := by
    rw [PMF.toMeasure_eq_withDensity_ratio p q hq hnozero]
    exact withDensity_absolutelyContinuous _ _
  change klDiv p.toMeasure ν =
      ∑' e : E, ENNReal.ofReal ((q e).toReal * klFun (((p e : ENNReal) / q e).toReal))
  rw [klDiv_eq_lintegral_klFun_of_ac hpν]
  have hrn : p.toMeasure.rnDeriv ν =ᵐ[ν] fun e ↦ (p e : ENNReal) / q e := by
    rw [PMF.toMeasure_eq_withDensity_ratio p q hq hnozero]
    exact Measure.rnDeriv_withDensity ν (by fun_prop)
  have hfun :
      (fun x ↦ ENNReal.ofReal (klFun (p.toMeasure.rnDeriv ν x).toReal)) =ᵐ[ν]
        fun e ↦ ENNReal.ofReal (klFun (((p e : ENNReal) / q e).toReal)) := by
    -- Replace the Radon-Nikodym derivative by the explicit density `p / q`.
    filter_upwards [hrn] with x hx
    simp [hx]
  rw [lintegral_congr_ae hfun]
  rw [lintegral_withDensity_eq_lintegral_mul Measure.count]
  · rw [lintegral_count]
    congr with e
    have hq_top : q e ≠ ⊤ :=
      ENNReal.ne_top_of_tsum_ne_top (ne_of_lt (hq.trans_lt ENNReal.one_lt_top)) e
    have hq_toReal_nonneg : 0 ≤ (q e).toReal := ENNReal.toReal_nonneg
    calc
      q e * ENNReal.ofReal (klFun (((p e : ENNReal) / q e).toReal)) =
          ENNReal.ofReal (q e).toReal *
            ENNReal.ofReal (klFun (((p e : ENNReal) / q e).toReal)) := by
        rw [ENNReal.ofReal_toReal hq_top]
      _ = ENNReal.ofReal ((q e).toReal * klFun (((p e : ENNReal) / q e).toReal)) := by
        rw [← ENNReal.ofReal_mul hq_toReal_nonneg]
  · fun_prop
  · fun_prop

end

namespace ProbabilityTheory

variable {S : Type u} [MeasurableSpace S]

/-- On a finite singleton-measurable alphabet, failure of
`(ν : Measure S) ≪ (μ : Measure S)` is witnessed by a singleton with zero `μ`-mass and nonzero
`ν`-mass. -/
theorem exists_singleton_mass_witness_of_not_absolutelyContinuous
    [Fintype S] [MeasurableSingletonClass S]
    (μ ν : ProbabilityMeasure S) (h_not_ac : ¬ (ν : Measure S) ≪ (μ : Measure S)) :
    ∃ a : S, (μ : Measure S) {a} = 0 ∧ (ν : Measure S) {a} ≠ 0 := by
  classical
  by_contra hNoWitness
  have hSingleton :
      ∀ a : S, (μ : Measure S) {a} = 0 → (ν : Measure S) {a} = 0 := by
    intro a hμa
    by_contra hνa
    exact hNoWitness ⟨a, hμa, hνa⟩
  have h_ac : (ν : Measure S) ≪ (μ : Measure S) := by
    refine Measure.AbsolutelyContinuous.mk ?_
    intro s hs hμs
    rw [← Measure.tsum_indicator_apply_singleton (μ := (ν : Measure S)) s hs]
    rw [ENNReal.tsum_eq_zero]
    intro a
    by_cases ha : a ∈ s
    · have hμsingle : (μ : Measure S) {a} = 0 := by
        apply le_antisymm
        · exact le_trans (measure_mono (Set.singleton_subset_iff.mpr ha)) (by simpa [hμs])
        · exact bot_le
      simp [Set.indicator_of_mem ha, hSingleton a hμsingle]
    · simp [Set.indicator_of_notMem ha]
  exact h_not_ac h_ac

end ProbabilityTheory

namespace InformationTheory

variable {S : Type u} [MeasurableSpace S]

/-- On a finite singleton-measurable alphabet, absolute continuity
identifies the KL divergence with the finite sum of its singleton gap terms. -/
theorem klDiv_eq_sum_klFun_of_absolutelyContinuous
    [Fintype S] [MeasurableSingletonClass S]
    (μ ν : ProbabilityMeasure S) (h_ac : (ν : Measure S) ≪ (μ : Measure S)) :
    klDiv (ν : Measure S) (μ : Measure S) =
      ∑ a : S,
        ENNReal.ofReal
          (((μ : Measure S) {a}).toReal *
            klFun ((((ν : Measure S) {a}) / ((μ : Measure S) {a})).toReal)) := by
  classical
  let p : PMF S := (ν : Measure S).toPMF
  let q : S → ENNReal := fun a ↦ (μ : Measure S) {a}
  have hq : (∑' a : S, q a) ≤ 1 := by
    -- Proof comment: the comparison singleton masses are exactly the PMF weights of `μ`.
    exact le_of_eq (by simpa [q, Measure.toPMF_apply] using (PMF.tsum_coe ((μ : Measure S).toPMF)))
  have hnozero : ∀ a ∈ p.support, q a ≠ 0 := by
    -- Proof comment: absolute continuity forces positive `ν`-atoms to sit over positive `μ`-atoms.
    intro a ha
    intro hqa
    have hνa : (ν : Measure S) {a} = 0 := h_ac hqa
    exact (PMF.mem_support_iff p a).1 ha (by simpa [p, Measure.toPMF_apply] using hνa)
  have hqMeasure : Measure.count.withDensity q = (μ : Measure S) := by
    -- Proof comment: on a finite singleton-measurable alphabet, weighting counting measure by the
    -- singleton masses `μ {a}` reconstructs `μ` itself.
    ext s hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs q, lintegral_count]
    exact Measure.tsum_indicator_apply_singleton (μ : Measure S) s hs
  -- Proof comment: use the discrete PMF KL expansion, now rewritten back to
  -- the ambient measure `(μ : Measure S)` via `hqMeasure`.
  calc
    klDiv (ν : Measure S) (μ : Measure S)
      = ∑' a : S,
          ENNReal.ofReal ((q a).toReal * klFun (((p a : ENNReal) / q a).toReal)) := by
            have hkl := PMF.klDiv_eq_tsum_klFun p q hq hnozero
            change klDiv p.toMeasure (Measure.count.withDensity q) = _ at hkl
            rw [hqMeasure] at hkl
            simpa only [p, Measure.toPMF_toMeasure] using hkl
    _ = ∑ a : S,
          ENNReal.ofReal
            (((μ : Measure S) {a}).toReal *
              klFun ((((ν : Measure S) {a}) / ((μ : Measure S) {a})).toReal)) := by
            simp only [tsum_fintype, p, q, Measure.toPMF_apply]

/-- On a finite singleton-measurable alphabet, absolute continuity
rewrites the KL divergence as the finite singleton logarithmic ratio sum. -/
theorem klDiv_toReal_eq_sum_logRatio_of_absolutelyContinuous
    [Fintype S] [MeasurableSingletonClass S]
    (μ ν : ProbabilityMeasure S) (h_ac : (ν : Measure S) ≪ (μ : Measure S)) :
    (klDiv (ν : Measure S) (μ : Measure S)).toReal =
      ∑ a : S,
        ((ν : Measure S) {a}).toReal *
          (Real.log ((ν : Measure S) {a}).toReal - Real.log ((μ : Measure S) {a}).toReal) := by
  classical
  let p : PMF S := (ν : Measure S).toPMF
  let q : S → ENNReal := fun a ↦ (μ : Measure S) {a}
  have hq : (∑' a : S, q a) ≤ 1 := by
    -- Proof comment: the comparison singleton masses sum to `1` because they come from `μ`.
    exact le_of_eq <| by
      simpa [q, Measure.toPMF_apply] using (PMF.tsum_coe ((μ : Measure S).toPMF))
  have hnozero : ∀ a ∈ p.support, q a ≠ 0 := by
    -- Proof comment: every atom in the support of `ν` must lie over a positive `μ`-atom.
    intro a ha
    intro hqa
    have hνa : (ν : Measure S) {a} = 0 := h_ac hqa
    exact (PMF.mem_support_iff p a).1 ha (by simpa [p, Measure.toPMF_apply] using hνa)
  have hterm_ne_top :
      ∀ a ∈ (Finset.univ : Finset S),
        ENNReal.ofReal
            (((μ : Measure S) {a}).toReal *
              klFun ((((ν : Measure S) {a}) / ((μ : Measure S) {a})).toReal)) ≠ ⊤ := by
    intro a ha
    exact ENNReal.ofReal_ne_top
  have hklReal :=
    congrArg ENNReal.toReal
      (InformationTheory.klDiv_eq_sum_klFun_of_absolutelyContinuous (μ := μ) (ν := ν) h_ac)
  rw [ENNReal.toReal_sum hterm_ne_top] at hklReal
  have hklGap :
      (klDiv (ν : Measure S) (μ : Measure S)).toReal =
        ∑ a : S,
          ((μ : Measure S) {a}).toReal *
            klFun ((((ν : Measure S) {a}) / ((μ : Measure S) {a})).toReal) := by
    refine hklReal.trans ?_
    refine Finset.sum_congr rfl ?_
    intro a ha
    rw [ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg
      (klFun_nonneg ENNReal.toReal_nonneg))]
  have hμmass :
      ∑ a : S, ((μ : Measure S) {a}).toReal = 1 := by
    calc
      ∑ a : S, ((μ : Measure S) {a}).toReal
        = ∑ a : S, ((((μ : Measure S).toPMF) a : ENNReal)).toReal := by
            simp [Measure.toPMF_apply]
      _ = (∑ a : S, (((μ : Measure S).toPMF) a : ENNReal)).toReal := by
            symm
            refine ENNReal.toReal_sum ?_
            intro a ha
            exact PMF.apply_ne_top _ _
      _ = (∑' a : S, ((μ : Measure S).toPMF) a).toReal := by rw [tsum_fintype]
      _ = 1 := by
            simpa using congrArg ENNReal.toReal (PMF.tsum_coe ((μ : Measure S).toPMF))
  have hνmass :
      ∑ a : S, ((ν : Measure S) {a}).toReal = 1 := by
    calc
      ∑ a : S, ((ν : Measure S) {a}).toReal
        = ∑ a : S, ((((ν : Measure S).toPMF) a : ENNReal)).toReal := by
            simp [Measure.toPMF_apply]
      _ = (∑ a : S, (((ν : Measure S).toPMF) a : ENNReal)).toReal := by
            symm
            refine ENNReal.toReal_sum ?_
            intro a ha
            exact PMF.apply_ne_top _ _
      _ = (∑' a : S, ((ν : Measure S).toPMF) a).toReal := by rw [tsum_fintype]
      _ = 1 := by
            simpa using congrArg ENNReal.toReal (PMF.tsum_coe ((ν : Measure S).toPMF))
  -- Proof comment: rewrite each finite KL term through `PMF.logRatio_eq_klFun_add_sub`, then the
  -- linear correction cancels because both singleton-mass sums are `1`.
  calc
    (klDiv (ν : Measure S) (μ : Measure S)).toReal
      = ∑ a : S,
          (((μ : Measure S) {a}).toReal *
            klFun ((((ν : Measure S) {a}) / ((μ : Measure S) {a})).toReal)) := hklGap
    _ = ∑ a : S,
          ((((ν : Measure S) {a}).toReal *
              (Real.log ((ν : Measure S) {a}).toReal -
                Real.log ((μ : Measure S) {a}).toReal)) +
            (((μ : Measure S) {a}).toReal - ((ν : Measure S) {a}).toReal)) := by
          refine Finset.sum_congr rfl ?_
          intro a ha
          have hterm := PMF.logRatio_eq_klFun_add_sub p q hq hnozero a
          have hterm' :
              (q a).toReal * klFun (((p a : ENNReal) / q a).toReal) =
                (p a).toReal * (Real.log (p a).toReal - Real.log (q a).toReal) +
                  ((q a).toReal - (p a).toReal) := by
            linarith [hterm]
          simpa [p, q, Measure.toPMF_apply] using hterm'
    _ = (∑ a : S,
          ((ν : Measure S) {a}).toReal *
            (Real.log ((ν : Measure S) {a}).toReal - Real.log ((μ : Measure S) {a}).toReal)) +
          ((∑ a : S, ((μ : Measure S) {a}).toReal) - (∑ a : S, ((ν : Measure S) {a}).toReal)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ∑ a : S,
          ((ν : Measure S) {a}).toReal *
            (Real.log ((ν : Measure S) {a}).toReal - Real.log ((μ : Measure S) {a}).toReal) := by
          rw [hμmass, hνmass]
          ring

/-- On a finite alphabet, absolute continuity lets one rewrite the
real-valued KL divergence as the finite sum of the singleton gap terms
`μ {a} * klFun (ν {a} / μ {a})`. -/
theorem klDiv_toReal_eq_sum_klFun_of_absolutelyContinuous {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α]
    (μ ν : ProbabilityMeasure α) (h_ac : (ν : Measure α) ≪ (μ : Measure α)) :
    (InformationTheory.klDiv (ν : Measure α) (μ : Measure α)).toReal =
      ∑ a : α,
        ((μ : Measure α) {a}).toReal *
          InformationTheory.klFun
            ((((ν : Measure α) {a}) / ((μ : Measure α) {a})).toReal) := by
  rw [klDiv_eq_sum_klFun_of_absolutelyContinuous μ ν h_ac,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact ENNReal.toReal_ofReal
    (mul_nonneg ENNReal.toReal_nonneg (klFun_nonneg ENNReal.toReal_nonneg))

/-- The finite-alphabet KL divergence is convex under convex
combinations of absolutely continuous probability-measure witnesses. -/
theorem klDiv_toReal_le_convexCombination {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
    (μ ν₁ ν₂ : ProbabilityMeasure α)
    (hν₁ : (ν₁ : Measure α) ≪ (μ : Measure α))
    (hν₂ : (ν₂ : Measure α) ≪ (μ : Measure α))
    (p : Set.Icc (0 : ℝ) 1) :
    let νp : ProbabilityMeasure α :=
      ⟨unitInterval.toNNReal p • (ν₁ : Measure α) +
          unitInterval.toNNReal (unitInterval.symm p) • (ν₂ : Measure α), inferInstance⟩
    (InformationTheory.klDiv (νp : Measure α) (μ : Measure α)).toReal ≤
      (p : ℝ) * (InformationTheory.klDiv (ν₁ : Measure α) (μ : Measure α)).toReal +
        (unitInterval.symm p : ℝ) *
          (InformationTheory.klDiv (ν₂ : Measure α) (μ : Measure α)).toReal := by
  classical
  -- Local instance justification (proof-local temporary data): The singleton KL formula needs an enumeration of the finite alphabet.
  letI : Fintype α := Fintype.ofFinite α
  let νp : ProbabilityMeasure α :=
    ⟨unitInterval.toNNReal p • (ν₁ : Measure α) +
        unitInterval.toNNReal (unitInterval.symm p) • (ν₂ : Measure α), inferInstance⟩
  let a : ℝ := p
  let b : ℝ := unitInterval.symm p
  have ha : 0 ≤ a := p.2.1
  have hb : 0 ≤ b := by
    simpa [b, unitInterval.coe_symm_eq] using (unitInterval.symm p).2.1
  have hab : a + b = 1 := by
    simp [a, b, unitInterval.coe_symm_eq]
  have hνp : (νp : Measure α) ≪ (μ : Measure α) :=
    (hν₁.smul_left (unitInterval.toNNReal p)).add_left
      (hν₂.smul_left (unitInterval.toNNReal (unitInterval.symm p)))
  have hνpFormula :=
    InformationTheory.klDiv_toReal_eq_sum_klFun_of_absolutelyContinuous (μ := μ) (ν := νp) hνp
  have hν₁Formula :=
    InformationTheory.klDiv_toReal_eq_sum_klFun_of_absolutelyContinuous (μ := μ) (ν := ν₁) hν₁
  have hν₂Formula :=
    InformationTheory.klDiv_toReal_eq_sum_klFun_of_absolutelyContinuous (μ := μ) (ν := ν₂) hν₂
  have hPointwise :
      ∀ x : α,
        ((μ : Measure α) {x}).toReal *
            InformationTheory.klFun ((((νp : Measure α) {x}) / ((μ : Measure α) {x})).toReal) ≤
          ((μ : Measure α) {x}).toReal *
            (a * InformationTheory.klFun
                  ((((ν₁ : Measure α) {x}) / ((μ : Measure α) {x})).toReal) +
              b * InformationTheory.klFun
                  ((((ν₂ : Measure α) {x}) / ((μ : Measure α) {x})).toReal)) := by
    intro x
    by_cases hμx : (μ : Measure α) {x} = 0
    · have hν₁x : (ν₁ : Measure α) {x} = 0 := hν₁ hμx
      have hν₂x : (ν₂ : Measure α) {x} = 0 := hν₂ hμx
      have hνpx : (νp : Measure α) {x} = 0 := by
        change
          (unitInterval.toNNReal p • (ν₁ : Measure α) +
              unitInterval.toNNReal (unitInterval.symm p) • (ν₂ : Measure α)) ({x} : Set α) = 0
        simp [Measure.add_apply, Measure.smul_apply, hν₁x, hν₂x]
      -- on a `μ`-null singleton, every absolutely continuous witness has zero
      -- mass, so the weighted KL summand vanishes.
      simp [hμx, hν₁x, hν₂x, hνpx]
    · have hνp_apply :
          (νp : Measure α) {x} =
            unitInterval.toNNReal p * (ν₁ : Measure α) {x} +
              unitInterval.toNNReal (unitInterval.symm p) * (ν₂ : Measure α) {x} := by
        simp [νp, Measure.add_apply, Measure.smul_apply]
      have hratio :
          ((((νp : Measure α) {x}) / ((μ : Measure α) {x})).toReal) =
            a * ((((ν₁ : Measure α) {x}) / ((μ : Measure α) {x})).toReal) +
              b * ((((ν₂ : Measure α) {x}) / ((μ : Measure α) {x})).toReal) := by
        have hμxReal :
            ((μ : Measure α) {x}).toReal ≠ 0 := by
          exact ENNReal.toReal_ne_zero.2 ⟨hμx, measure_ne_top _ _⟩
        rw [hνp_apply, ENNReal.toReal_div]
        rw [ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))]
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div]
        simp [a, b, unitInterval.coe_symm_eq]
        field_simp [hμxReal]
      have hRatio₁Nonneg :
          0 ≤ ((((ν₁ : Measure α) {x}) / ((μ : Measure α) {x})).toReal) :=
        ENNReal.toReal_nonneg
      have hRatio₂Nonneg :
          0 ≤ ((((ν₂ : Measure α) {x}) / ((μ : Measure α) {x})).toReal) :=
        ENNReal.toReal_nonneg
      have hKl :
          InformationTheory.klFun ((((νp : Measure α) {x}) / ((μ : Measure α) {x})).toReal) ≤
            a * InformationTheory.klFun
                  ((((ν₁ : Measure α) {x}) / ((μ : Measure α) {x})).toReal) +
              b * InformationTheory.klFun
                  ((((ν₂ : Measure α) {x}) / ((μ : Measure α) {x})).toReal) := by
        -- after rewriting the mixed density ratio as the convex combination of the
        -- endpoint density ratios, convexity of `klFun` gives the one-point KL bound.
        rw [hratio]
        exact InformationTheory.convexOn_klFun.2
          (by simpa using hRatio₁Nonneg)
          (by simpa using hRatio₂Nonneg)
          ha hb hab
      exact mul_le_mul_of_nonneg_left hKl ENNReal.toReal_nonneg
  -- sum the pointwise convexity bound over the finite alphabet and factor the two
  -- weight coefficients back out of the finite sums.
  calc
    (InformationTheory.klDiv (νp : Measure α) (μ : Measure α)).toReal
        = ∑ x : α,
            ((μ : Measure α) {x}).toReal *
              InformationTheory.klFun
                ((((νp : Measure α) {x}) / ((μ : Measure α) {x})).toReal) := by
            simpa using hνpFormula
    _ ≤ ∑ x : α,
          ((μ : Measure α) {x}).toReal *
            (a * InformationTheory.klFun
                  ((((ν₁ : Measure α) {x}) / ((μ : Measure α) {x})).toReal) +
              b * InformationTheory.klFun
                  ((((ν₂ : Measure α) {x}) / ((μ : Measure α) {x})).toReal)) := by
          exact Finset.sum_le_sum (fun x _ ↦ hPointwise x)
    _ = a * ∑ x : α,
          ((μ : Measure α) {x}).toReal *
            InformationTheory.klFun
              ((((ν₁ : Measure α) {x}) / ((μ : Measure α) {x})).toReal) +
        b * ∑ x : α,
          ((μ : Measure α) {x}).toReal *
            InformationTheory.klFun
              ((((ν₂ : Measure α) {x}) / ((μ : Measure α) {x})).toReal) := by
          calc
            ∑ x : α,
                ((μ : Measure α) {x}).toReal *
                  (a * InformationTheory.klFun
                        ((((ν₁ : Measure α) {x}) / ((μ : Measure α) {x})).toReal) +
                    b * InformationTheory.klFun
                        ((((ν₂ : Measure α) {x}) / ((μ : Measure α) {x})).toReal))
                = ∑ x : α,
                    (a *
                        (((μ : Measure α) {x}).toReal *
                          InformationTheory.klFun
                            ((((ν₁ : Measure α) {x}) / ((μ : Measure α) {x})).toReal)) +
                      b *
                        (((μ : Measure α) {x}).toReal *
                          InformationTheory.klFun
                            ((((ν₂ : Measure α) {x}) / ((μ : Measure α) {x})).toReal))) := by
                    refine Finset.sum_congr rfl fun x _ ↦ ?_
                    ring
            _ = ∑ x : α,
                  a *
                    (((μ : Measure α) {x}).toReal *
                      InformationTheory.klFun
                        ((((ν₁ : Measure α) {x}) / ((μ : Measure α) {x})).toReal)) +
                ∑ x : α,
                  b *
                    (((μ : Measure α) {x}).toReal *
                      InformationTheory.klFun
                        ((((ν₂ : Measure α) {x}) / ((μ : Measure α) {x})).toReal)) := by
                  rw [Finset.sum_add_distrib]
            _ = a * ∑ x : α,
                  ((μ : Measure α) {x}).toReal *
                    InformationTheory.klFun
                      ((((ν₁ : Measure α) {x}) / ((μ : Measure α) {x})).toReal) +
                b * ∑ x : α,
                  ((μ : Measure α) {x}).toReal *
                    InformationTheory.klFun
                      ((((ν₂ : Measure α) {x}) / ((μ : Measure α) {x})).toReal) := by
                  rw [Finset.mul_sum, Finset.mul_sum]
    _ = a * (InformationTheory.klDiv (ν₁ : Measure α) (μ : Measure α)).toReal +
        b * (InformationTheory.klDiv (ν₂ : Measure α) (μ : Measure α)).toReal := by
          rw [hν₁Formula, hν₂Formula]
    _ = (p : ℝ) * (InformationTheory.klDiv (ν₁ : Measure α) (μ : Measure α)).toReal +
        (unitInterval.symm p : ℝ) *
          (InformationTheory.klDiv (ν₂ : Measure α) (μ : Measure α)).toReal := by
          rfl

end InformationTheory
