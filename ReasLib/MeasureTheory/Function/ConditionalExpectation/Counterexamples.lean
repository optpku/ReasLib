/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Function.ConditionalExpectation.Lower

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Positivity

/-!
# Interval preservation for lower conditional expectation

Give the positive integers probability masses proportional to the inverse squares
of their values. The coordinate random variable is finite and nonnegative, so its
negative part is integrable, but its mean is infinite. Conditioning on the trivial
σ-algebra gives a constant infinite lower conditional expectation, showing that
integrability of the negative part alone does not ensure almost-sure preservation
of membership in the interval of finite extended reals.
-/

public section

open scoped ENNReal MeasureTheory

namespace MeasureTheory

universe u

/-- The natural-number coordinate under normalized inverse-square masses is finite almost surely
and has zero negative part. Conditioning on the trivial σ-algebra gives constant infinity for
both its conditional Lebesgue expectation and its signed lower conditional expectation. -/
private theorem counterexample_data :
    ∃ (P : Measure (ULift.{u} ℕ)) (_ : IsProbabilityMeasure P)
      (Xenn : ULift.{u} ℕ → ℝ≥0∞) (X : ULift.{u} ℕ → ℝ),
      (∀ᵐ n ∂P, Xenn n ∈ Set.Iio (∞ : ℝ≥0∞)) ∧
      (P⁻[Xenn|⊥] = fun _ ↦ ∞) ∧
      (lowerCondExp P ⊥ X = fun _ ↦ (⊤ : EReal)) ∧
      Integrable (fun n ↦ (X n)⁻) P := by
  let Ω' := ULift.{u} ℕ
  let harm : Ω' → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((1 : ℝ) / (n.down : ℝ))
  let f : Ω' → ℝ≥0∞ := fun n ↦ harm n * harm n
  have htsum_f :
      (∑' n : Ω', f n) = ∑' n : ℕ, ENNReal.ofReal ((1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) := by
    calc
      (∑' n : Ω', f n) =
          ∑' n : Ω', ENNReal.ofReal ((1 : ℝ) / (n.down : ℝ) ^ (2 : ℕ)) := by
        apply tsum_congr
        intro n
        dsimp [f, harm]
        rw [← ENNReal.ofReal_mul (by positivity), pow_two, div_mul_div_comm, one_mul]
      _ = _ := (Equiv.ulift : Ω' ≃ ℕ).tsum_eq
        (fun n : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / (n : ℝ) ^ (2 : ℕ)))
  have hf0 : (∑' n, f n) ≠ 0 := by
    rw [htsum_f]
    let g : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((1 : ℝ) / (n : ℝ) ^ (2 : ℕ))
    have h1 : 0 < g 1 := by
      simp [g]
    have hle : g 1 ≤ ∑' n : ℕ, g n := ENNReal.le_tsum 1
    intro hzero
    rw [hzero] at hle
    exact (not_lt_of_ge hle) h1
  have hf_top : (∑' n, f n) ≠ ∞ := by
    rw [htsum_f]
    exact ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide)).tsum_ofReal_ne_top
  let p : PMF Ω' := PMF.normalize f hf0 hf_top
  let P : Measure Ω' := p.toMeasure
  have hP : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure p
  let Xenn : Ω' → ℝ≥0∞ := fun n ↦ n.down
  let X : Ω' → ℝ := fun n ↦ n.down
  let c : ℝ≥0∞ := (∑' n, f n)⁻¹
  have hsingleton (n : Ω') : MeasurableSet ({n} : Set Ω') := by
    have hpre : ULift.down ⁻¹' ({n.down} : Set ℕ) = ({n} : Set Ω') := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ULift.down_inj
    rw [← hpre]
    exact measurable_down (measurableSet_singleton n.down)
  have hsingle (n : Ω') : P {n} = p n := by
    simpa [P] using (PMF.toMeasure_apply_singleton p n (hsingleton n))
  have hcancel (n : Ω') (hn : n.down ≠ 0) : Xenn n * harm n = 1 := by
    have hn' : (n.down : ℝ) ≠ 0 := by
      exact_mod_cast hn
    change ((n.down : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 : ℝ) / (n.down : ℝ)) = 1
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n.down),
      mul_one_div_cancel hn', ENNReal.ofReal_one]
  have hterm (n : Ω') : Xenn n * P {n} = harm n * c := by
    rw [hsingle, PMF.normalize_apply]
    rcases eq_or_ne n.down 0 with hzero | hn
    · have : n = ⟨0⟩ := by
        cases n
        simp_all
      subst this
      simp [Xenn, harm, f, c]
    · calc
        Xenn n * (f n * c) = (Xenn n * f n) * c := by ac_rfl
        _ = ((Xenn n * harm n) * harm n) * c := by simp [f, mul_assoc]
        _ = harm n * c := by simp [hcancel n hn]
  have hharm_top_nat : (∑' n : ℕ, ENNReal.ofReal ((1 : ℝ) / (n : ℝ))) = ∞ := by
    by_contra htop
    have hs : Summable (fun n : ℕ ↦ (ENNReal.ofReal ((1 : ℝ) / (n : ℝ))).toReal) :=
      ENNReal.summable_toReal htop
    have hs' : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
      exact hs.congr fun n ↦ ENNReal.toReal_ofReal (by positivity)
    exact Real.not_summable_one_div_natCast hs'
  have htsum_harm :
      (∑' n : Ω', harm n) = ∑' n : ℕ, ENNReal.ofReal ((1 : ℝ) / (n : ℝ)) := by
    simpa [Ω', harm] using
      (Equiv.tsum_eq Equiv.ulift (fun n : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / (n : ℝ))))
  have hharm_top : (∑' n : Ω', harm n) = ∞ := by
    rw [htsum_harm]
    exact hharm_top_nat
  have hc0 : c ≠ 0 := by
    simp [c, hf_top]
  have hX_top : ∫⁻ n, Xenn n ∂P = ∞ := by
    calc
      ∫⁻ n, Xenn n ∂P = ∑' n, Xenn n * P {n} := by
        simpa [Xenn] using
          (@lintegral_countable' Ω' _ P inferInstance ⟨hsingleton⟩ Xenn)
      _ = ∑' n, harm n * c := by
        exact tsum_congr hterm
      _ = (∑' n, harm n) * c := by
        rw [ENNReal.tsum_mul_right]
      _ = ∞ := by
        simp [hharm_top, hc0]
  have hcond_top : P⁻[Xenn|⊥] = fun _ ↦ ∞ := by
    simpa [hX_top] using (@condLExp_bot Ω' _ P hP Xenn)
  have hXenn_finite : ∀ᵐ n ∂P, Xenn n ∈ Set.Iio (∞ : ℝ≥0∞) := by
    filter_upwards with n
    simp [Xenn]
  have hpos_eq : (fun n ↦ ENNReal.ofReal (X n)) = Xenn := by
    funext n
    simp [X, Xenn]
  have hneg_zero : (fun n ↦ ENNReal.ofReal (-X n)) = (0 : Ω' → ℝ≥0∞) := by
    funext n
    exact ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg n.down))
  have hlower_top : lowerCondExp P ⊥ X = fun _ ↦ (⊤ : EReal) := by
    funext n
    rw [lowerCondExp, hpos_eq, hcond_top, hneg_zero, condLExp_zero]
    simp
  have hXneg : Integrable (fun n ↦ (X n)⁻) P := by
    have hzero : (fun n ↦ (X n)⁻) = (0 : Ω' → ℝ) := by
      funext n
      exact negPart_eq_zero.mpr (Nat.cast_nonneg n.down)
    rw [hzero]
    exact integrable_zero _ _ _
  exact ⟨P, hP, Xenn, X, hXenn_finite, hcond_top, hlower_top, hXneg⟩

/-- An almost-surely finite nonnegative function can take values in a finite-valued interval
while its conditional Lebesgue expectation leaves that interval almost surely. -/
private theorem not_condLExp_mem_interval_ae_aux :
    ¬ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {ℱ : MeasurableSpace Ω} {I : Set ℝ≥0∞} {X : Ω → ℝ≥0∞},
        ℱ ≤ mΩ →
        Set.OrdConnected I →
        (∀ x ∈ I, x < ∞) →
        (∀ᵐ ω ∂P, X ω ∈ I) →
        ∀ᵐ ω ∂P, P⁻[X|ℱ] ω ∈ I := by
  intro h
  obtain ⟨P, hP, X, _, hX_finite, hcond_top, _, _⟩ := counterexample_data.{u}
  have hbad :
      ∀ᵐ n ∂P, P⁻[X|⊥] n ∈ Set.Iio (∞ : ℝ≥0∞) :=
    @h _ _ P hP ⊥ _ X bot_le Set.ordConnected_Iio (fun _ hx ↦ hx) hX_finite
  rw [hcond_top] at hbad
  have hzero : P = 0 := by
    simpa [Filter.eventually_false_iff_eq_bot] using hbad
  exact @IsProbabilityMeasure.ne_zero _ _ P hP hzero

/-- Integrability of the negative part alone does not ensure that lower conditional expectation
preserves almost-sure membership in an interval of extended reals. A nonnegative real random
variable has zero negative part, yet its lower conditional expectation given the trivial σ-algebra
can be constantly `⊤`, outside the interval of finite extended reals. -/
theorem not_lowerCondExp_mem_interval_ae :
    ¬ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {ℱ : MeasurableSpace Ω} {I : Set EReal} {X : Ω → ℝ},
        ℱ ≤ mΩ →
        Set.OrdConnected I →
        Integrable (fun ω ↦ (X ω)⁻) P →
        (∀ᵐ ω ∂P, (X ω : EReal) ∈ I) →
        ∀ᵐ ω ∂P, lowerCondExp P ℱ X ω ∈ I := by
  intro h
  obtain ⟨P, hP, _, X, _, _, hlower_top, hXneg⟩ := counterexample_data.{u}
  have hXI : ∀ᵐ n ∂P, (X n : EReal) ∈ Set.Ioo (⊥ : EReal) ⊤ := by
    filter_upwards with n
    exact ⟨EReal.bot_lt_coe (X n), EReal.coe_lt_top (X n)⟩
  have hbad :
      ∀ᵐ n ∂P, lowerCondExp P ⊥ X n ∈ Set.Ioo (⊥ : EReal) ⊤ :=
    @h _ _ P hP ⊥ _ X bot_le Set.ordConnected_Ioo hXneg hXI
  rw [hlower_top] at hbad
  have hzero : P = 0 := by
    simpa [Filter.eventually_false_iff_eq_bot] using hbad
  exact @IsProbabilityMeasure.ne_zero _ _ P hP hzero

end MeasureTheory
