/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Probability.Notation
import Mathlib.Tactic.Ring

/-!
# Bernoulli laws

A real random variable with the one-trial binomial law of parameter `q` is almost
surely zero or one. Its probability of being one and its expectation both equal
`q`, and its moment generating function at `t` is `1 + q * (exp t - 1)`.

For Bernoulli measures on `Bool`, an interior parameter gives positive mass to both
atoms and hence dominates every Bernoulli measure. At an endpoint, absolute
continuity requires equal parameters, while mutual singularity requires opposite
endpoints.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 5 and 7.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory unitInterval

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)

/-- A real random variable with law `Bin(ℝ, 1, q)` is almost surely `0` or `1`. -/
lemma HasLaw.ae_eq_zero_or_one_of_binomial_one {Y : Ω → ℝ} {q : I}
    (hY : HasLaw Y (Bin(ℝ, 1, q)) P) :
    ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1 := by
  have hMeasZeroOrOne : Measurable fun x : ℝ ↦ x = 0 ∨ x = 1 := by
    fun_prop
  have htarget : ∀ᵐ x ∂(Bin(ℝ, 1, q)), x = 0 ∨ x = 1 := by
    have hNat : HasLaw (fun n : ℕ ↦ (n : ℝ)) (Bin(ℝ, 1, q)) (Bin(1, q)) := by
      refine ⟨?_, rfl⟩
      have hmeas : Measurable (fun n : ℕ ↦ (n : ℝ)) := by fun_prop
      exact hmeas.aemeasurable
    -- The one-trial binomial law on `ℕ` only charges `0` and `1`.
    have hModel : ∀ᵐ x : ℕ ∂(Bin(1, q)), (x : ℝ) = 0 ∨ (x : ℝ) = 1 := by
      have hle :
          ∀ᵐ x ∂(Bin(1, q)), x ≤ 1 :=
        ProbabilityTheory.ae_le_of_hasLaw_binomial (P := Bin(1, q)) (X := id)
          (p := q) (n := 1) HasLaw.id
      filter_upwards [hle] with x hx
      interval_cases x <;> simp
    exact (ProbabilityTheory.HasLaw.ae_iff (X := fun n : ℕ ↦ (n : ℝ))
      (μ := Bin(ℝ, 1, q)) (P := Bin(1, q)) hNat
      (p := fun x => x = 0 ∨ x = 1) hMeasZeroOrOne).1 hModel
  -- Transfer the `{0,1}`-valued statement from the model law to `Y`.
  exact (ProbabilityTheory.HasLaw.ae_iff (X := Y) (μ := Bin(ℝ, 1, q)) (P := P) hY
    (p := fun x => x = 0 ∨ x = 1) hMeasZeroOrOne).2 htarget

variable [IsProbabilityMeasure P] in
/-- A real random variable with law `Bin(ℝ, 1, q)` is integrable because it is
almost surely bounded by `1`. -/
lemma HasLaw.integrable_of_binomial_one {Y : Ω → ℝ} {q : I}
    (hY : HasLaw Y (Bin(ℝ, 1, q)) P) :
    Integrable Y P := by
  -- The a.s. `{0,1}`-valued description gives the uniform `‖Y‖ ≤ 1` bound.
  refine MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (1 : ℝ))
    hY.aemeasurable.aestronglyMeasurable ?_
  filter_upwards [HasLaw.ae_eq_zero_or_one_of_binomial_one (P := P) hY] with ω hω
  rcases hω with h0 | h1
  · simp [h0]
  · simp [h1]

/-- On `{0, 1}`, the exponential kernel is affine. -/
private lemma exp_mul_eq_one_add_mul_of_zero_or_one {t x : ℝ} (hx : x = 0 ∨ x = 1) :
    Real.exp (t * x) = 1 + (Real.exp t - 1) * x := by
  rcases hx with rfl | rfl <;> simp [sub_eq_add_neg]

/-- The success event of a real one-trial binomial random variable has mass
`ENNReal.ofReal q`. -/
lemma HasLaw.measure_eq_one_of_binomial_one {Y : Ω → ℝ} {q : I}
    (hY : HasLaw Y (Bin(ℝ, 1, q)) P) :
    P {ω | Y ω = 1} = ENNReal.ofReal (q : ℝ) := by
  have hBin : Bin(ℝ, 1, q) ({1} : Set ℝ) = ENNReal.ofReal (q : ℝ) := by
    calc
      Bin(ℝ, 1, q) ({1} : Set ℝ) = Bin(1, q) ({1} : Set ℕ) := by
        simpa only [Nat.cast_one] using
          (map_cast_binomial_singleton (R := ℝ) 1 1 q).trans (binomial_singleton 1 1 q).symm
      _ = ENNReal.ofReal (q : ℝ) := by
        rw [binomial_singleton]
        simp
  -- Rewrite the success event as the singleton mass of the pushforward law.
  calc
    P {ω | Y ω = 1} = P.map Y ({1} : Set ℝ) := by
      simpa [Set.preimage, Set.mem_ofPred_eq] using
        (Measure.map_apply_of_aemeasurable hY.aemeasurable (measurableSet_singleton 1)).symm
    _ = Bin(ℝ, 1, q) ({1} : Set ℝ) := by
      rw [hY.map_eq]
    _ = ENNReal.ofReal (q : ℝ) := hBin

/-- A real random variable with law `Bin(ℝ, 1, q)` has expectation `q`. -/
lemma HasLaw.integral_of_binomial_one {Y : Ω → ℝ} {q : I}
    (hY : HasLaw Y (Bin(ℝ, 1, q)) P) :
    P[Y] = (q : ℝ) := by
  have hEventNull : NullMeasurableSet {ω | Y ω = 1} P :=
    hY.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 1)
  have hIndicator :
      (fun ω ↦ Y ω) =ᵐ[P] Set.indicator {ω | Y ω = 1} (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [HasLaw.ae_eq_zero_or_one_of_binomial_one (P := P) hY] with ω hω
    rcases hω with h0 | h1
    · simp [Set.indicator, h0]
    · simp [Set.indicator, h1]
  -- On `{0,1}`, the variable is the indicator of its success event.
  calc
    P[Y] = ∫ ω, Set.indicator {ω | Y ω = 1} (fun _ ↦ (1 : ℝ)) ω ∂P := by
      exact integral_congr_ae hIndicator
    _ = P.real {ω | Y ω = 1} := by
      rw [MeasureTheory.integral_indicator₀ hEventNull, MeasureTheory.setIntegral_const]
      simp
    _ = (P {ω | Y ω = 1}).toReal := by
      rw [MeasureTheory.Measure.real_def]
    _ = (ENNReal.ofReal (q : ℝ)).toReal := by
      rw [HasLaw.measure_eq_one_of_binomial_one (P := P) hY]
    _ = (q : ℝ) := by
      exact ENNReal.toReal_ofReal q.2.1

variable [IsProbabilityMeasure P] in
/-- At every real parameter `t`, the moment generating function of a real random
variable with law `Bin(ℝ, 1, q)` is `1 + q (exp t - 1)`. -/
lemma HasLaw.mgf_of_binomial_one {Y : Ω → ℝ} {q : I} (t : ℝ)
    (hY : HasLaw Y (Bin(ℝ, 1, q)) P) :
    mgf Y P t = 1 + (q : ℝ) * (Real.exp t - 1) := by
  have hY_int : Integrable Y P := HasLaw.integrable_of_binomial_one (P := P) hY
  -- Replace `exp (t * Y)` by its affine `{0,1}`-valued form and integrate termwise.
  rw [ProbabilityTheory.mgf]
  calc
    P[fun ω ↦ Real.exp (t * Y ω)] = P[fun ω ↦ 1 + (Real.exp t - 1) * Y ω] := by
      refine integral_congr_ae ?_
      filter_upwards [HasLaw.ae_eq_zero_or_one_of_binomial_one (P := P) hY] with ω hω
      simp [exp_mul_eq_one_add_mul_of_zero_or_one hω]
    _ = P[fun _ ↦ (1 : ℝ)] + (Real.exp t - 1) * P[Y] := by
      rw [integral_add (integrable_const _) (hY_int.const_mul _), integral_const_mul]
    _ = 1 + (Real.exp t - 1) * P[Y] := by
      simp
    _ = 1 + (q : ℝ) * (Real.exp t - 1) := by
      rw [HasLaw.integral_of_binomial_one (P := P) hY]
      ring

open MeasureTheory.Measure

-- Proof sketch: when `0 < p < 1`, both atoms of `Bool` have positive `Ber_p`-mass, so every
-- `Ber_p`-null measurable set is empty and hence also `Ber_q`-null.
/-- A Bernoulli law with parameter in `(0,1)` has no nonempty null
sets. -/
private lemma bernoulliNullSet_eq_empty_of_zero_lt_one (p : NNReal) (hp_pos : 0 < p)
    (hp_lt_one : p < 1) {s : Set Bool}
    (hs : ProbabilityTheory.bernoulliMeasure true false
      ⟨(p : ℝ), NNReal.coe_nonneg p, by exact_mod_cast hp_lt_one.le⟩ s = 0) :
    s = ∅ := by
  have hp_pos_real : 0 < (p : ℝ) := by exact_mod_cast hp_pos
  have hp_lt_one_real : (p : ℝ) < 1 := by exact_mod_cast hp_lt_one
  have hp_compl : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt_one_real
  let r : Set.Icc (0 : ℝ) 1 := ⟨(p : ℝ), NNReal.coe_nonneg p, hp_lt_one_real.le⟩
  refine Set.eq_empty_iff_forall_notMem.2 fun b hb ↦ ?_
  have hpos : 0 < ProbabilityTheory.bernoulliMeasure true false r {b} := by
    cases b with
    | false =>
      rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem r
        (measurableSet_singleton false) (by simp) (by simp)]
      apply ENNReal.coe_pos.mpr
      apply NNReal.coe_pos.mp
      simpa only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, r] using hp_compl
    | true =>
      rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem r
        (measurableSet_singleton true) (by simp) (by simp)]
      apply ENNReal.coe_pos.mpr
      apply NNReal.coe_pos.mp
      simpa only [unitInterval.coe_toNNReal, r] using hp_pos_real
  have hle : ProbabilityTheory.bernoulliMeasure true false r {b} ≤ 0 := by
    rw [← hs]
    exact measure_mono (Set.singleton_subset_iff.mpr hb)
  exact (not_lt_of_ge hle) hpos

/-- If `p ∈ (0,1)`, then every Bernoulli law `Ber_q` is absolutely
continuous with respect to `Ber_p`. -/
theorem bernoulli_absolutelyContinuous_of_mem_Ioo (p q : NNReal) (hq : q ≤ 1)
    (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    ProbabilityTheory.bernoulliMeasure true false
      ⟨(q : ℝ), NNReal.coe_nonneg q, by exact_mod_cast hq⟩ ≪
    ProbabilityTheory.bernoulliMeasure true false
      ⟨(p : ℝ), NNReal.coe_nonneg p, by exact_mod_cast hp_lt_one.le⟩ := by
  refine AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  -- A `Ber_p`-null set is empty, so its `Ber_q`-mass vanishes as well.
  have hs_empty := bernoulliNullSet_eq_empty_of_zero_lt_one p hp_pos hp_lt_one hs
  simpa [hs_empty]

private lemma bernoulli_param_eq_zero_of_true_null (q : NNReal) (hq : q ≤ 1)
    (hz : bernoulliMeasure true false
      ⟨(q : ℝ), NNReal.coe_nonneg q, by exact_mod_cast hq⟩ {true} = 0) : q = 0 := by
  let r : I := ⟨(q : ℝ), NNReal.coe_nonneg q, by exact_mod_cast hq⟩
  have hreal : (bernoulliMeasure true false r).real {true} = 0 := by
    change bernoulliMeasure true false r {true} = 0 at hz
    simp only [Measure.real_def, hz, ENNReal.toReal_zero]
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem r
    (measurableSet_singleton true) (by simp) (by simp)] at hreal
  change (q : ℝ) = 0 at hreal
  exact_mod_cast hreal

private lemma bernoulli_param_eq_one_of_false_null (q : NNReal) (hq : q ≤ 1)
    (hz : bernoulliMeasure true false
      ⟨(q : ℝ), NNReal.coe_nonneg q, by exact_mod_cast hq⟩ {false} = 0) : q = 1 := by
  let r : I := ⟨(q : ℝ), NNReal.coe_nonneg q, by exact_mod_cast hq⟩
  have hreal : (bernoulliMeasure true false r).real {false} = 0 := by
    change bernoulliMeasure true false r {false} = 0 at hz
    simp only [Measure.real_def, hz, ENNReal.toReal_zero]
  rw [bernoulliMeasure_real_apply_of_notMem_of_mem r
    (measurableSet_singleton false) (by simp) (by simp)] at hreal
  change 1 - (q : ℝ) = 0 at hreal
  have hq_one : (q : ℝ) = 1 := (sub_eq_zero.mp hreal).symm
  exact_mod_cast hq_one

-- Proof sketch: if `p` is `0` or `1`, then `Ber_p` is a Dirac mass; absolute continuity of
-- `Ber_q` with respect to this Dirac measure forces `Ber_q` to be the same Dirac mass.
/-- If `p ∈ {0,1}`, then `Ber_q ≪ Ber_p` holds exactly when `q = p`. -/
theorem bernoulli_absolutelyContinuous_iff_of_endpoint (p q : NNReal) (hq : q ≤ 1)
    (hp_extreme : p = 0 ∨ p = 1) :
    bernoulliMeasure true false ⟨(q : ℝ), NNReal.coe_nonneg q, by exact_mod_cast hq⟩ ≪
      bernoulliMeasure true false ⟨(p : ℝ), NNReal.coe_nonneg p, by
        rcases hp_extreme with rfl | rfl <;> simp⟩ ↔ q = p := by
  rcases hp_extreme with rfl | rfl
  · constructor
    · intro h
      apply bernoulli_param_eq_zero_of_true_null q hq
      refine h ?_
      change bernoulliMeasure true false 0 {true} = 0
      simp [Set.indicator]
    · intro hq_zero
      subst hq_zero
      exact AbsolutelyContinuous.rfl
  · constructor
    · intro h
      apply bernoulli_param_eq_one_of_false_null q hq
      refine h ?_
      change bernoulliMeasure true false 1 {false} = 0
      simp [Set.indicator]
    · intro hq_one
      subst hq_one
      exact AbsolutelyContinuous.rfl

private lemma mem_nullSet_of_mutuallySingular_dirac {μ : Measure Bool} {b : Bool}
    (h : μ ⟂ₘ dirac b) : b ∈ h.nullSet := by
  by_contra hb
  have hb_compl : b ∈ h.nullSetᶜ := hb
  have hzero := h.measure_compl_nullSet
  rw [dirac_apply_of_mem hb_compl] at hzero
  exact one_ne_zero hzero

-- Proof sketch: for degenerate `Ber_p`, the only way for `Ber_q` and `Ber_p` to be supported on
-- disjoint atoms is for `Ber_q` to be the complementary Dirac measure, i.e. `q = 1 - p`.
/-- If `p ∈ {0,1}`, then `Ber_q` and `Ber_p` are singular exactly when
`q = 1 - p`. -/
theorem bernoulli_mutuallySingular_iff_of_endpoint (p q : NNReal) (hq : q ≤ 1)
    (hp_extreme : p = 0 ∨ p = 1) :
    bernoulliMeasure true false ⟨(q : ℝ), NNReal.coe_nonneg q, by exact_mod_cast hq⟩ ⟂ₘ
      bernoulliMeasure true false ⟨(p : ℝ), NNReal.coe_nonneg p, by
        rcases hp_extreme with rfl | rfl <;> simp⟩ ↔ q = 1 - p := by
  rcases hp_extreme with rfl | rfl
  · rw [tsub_zero]
    constructor
    · intro h
      change _ ⟂ₘ bernoulliMeasure true false 0 at h
      rw [bernoulliMeasure_zero] at h
      apply bernoulli_param_eq_one_of_false_null q hq
      exact measure_mono_null
        (Set.singleton_subset_iff.mpr (mem_nullSet_of_mutuallySingular_dirac h)) h.measure_nullSet
    · intro hq_one
      subst hq_one
      change bernoulliMeasure true false 1 ⟂ₘ bernoulliMeasure true false 0
      rw [bernoulliMeasure_one, bernoulliMeasure_zero]
      refine MutuallySingular.mk (s := ({false} : Set Bool)) (t := ({true} : Set Bool)) ?_ ?_ ?_
      · simp [Set.indicator]
      · simp [Set.indicator]
      · intro b _
        cases b <;> simp
  · rw [tsub_self]
    constructor
    · intro h
      change _ ⟂ₘ bernoulliMeasure true false 1 at h
      rw [bernoulliMeasure_one] at h
      apply bernoulli_param_eq_zero_of_true_null q hq
      exact measure_mono_null
        (Set.singleton_subset_iff.mpr (mem_nullSet_of_mutuallySingular_dirac h)) h.measure_nullSet
    · intro hq_zero
      subst hq_zero
      change bernoulliMeasure true false 0 ⟂ₘ bernoulliMeasure true false 1
      rw [bernoulliMeasure_zero, bernoulliMeasure_one]
      refine MutuallySingular.mk (s := ({true} : Set Bool)) (t := ({false} : Set Bool)) ?_ ?_ ?_
      · simp [Set.indicator]
      · simp [Set.indicator]
      · intro b _
        cases b <;> simp

end ProbabilityTheory
