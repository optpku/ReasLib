/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import ReasLib.Probability.DiscreteLaw
public import ReasLib.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum

/-!
# Fair coins and their indicator laws

The fair-coin mass function gives each Boolean outcome probability one half.
The real-valued heads and tails indicators are distinct functions with the
same law. The module computes the indicator mass function, its cumulative
distribution function, and its expectation of one half.

The countable product of fair Boolean outcome measures defines the probability
law of a sequence of independent fair coins.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

noncomputable section

open scoped BigOperators ENNReal ProbabilityTheory unitInterval

namespace FairCoin

/-- The Bernoulli sequence space `{0,1}^ℕ`, modeled as `ℕ → Bool`. -/
abbrev Sequence := ℕ → Bool

/-- The fair Bernoulli product measure on sequences of Boolean outcomes. -/
@[expose] def sequenceMeasure : MeasureTheory.Measure Sequence :=
  MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformOnFintype Bool).toMeasure

/-- The fair Bernoulli product measure has total mass one. -/
instance instIsProbabilityMeasureSequenceMeasure :
    MeasureTheory.IsProbabilityMeasure sequenceMeasure := by
  unfold sequenceMeasure
  infer_instance

/-- `ENNReal.ofReal (1 / 2)` is the ENNReal half mass. -/
private theorem ennrealHalf :
    ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos]
  · norm_num
  · norm_num

/-- `ENNReal.ofReal (1 / 4)` is the ENNReal quarter mass. -/
private theorem ennrealQuarter :
    ENNReal.ofReal (1 / 4 : ℝ) = (1 / 4 : ℝ≥0∞) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos]
  · norm_num
  · norm_num

/-- The fair-coin success probability `1 / 2` as an element of the unit interval. -/
def fairProb : I :=
  ⟨(1 / 2 : ℝ), by
    change (1 / 2 : ℝ) ∈ Set.Icc 0 1
    constructor <;> norm_num⟩

/-- The fair-coin Bernoulli parameter has real value `1 / 2`. -/
theorem coe_fairProb : (fairProb : ℝ) = 1 / 2 := by
  unfold fairProb
  rfl

/-- Dividing a quarter mass by the half-mass marginal gives a half. -/
private theorem quarterMassDivHalf :
    (1 / 4 : ℝ≥0∞) / (1 / 2 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
  have hreal :
      ((1 / 4 : ℝ≥0∞) / (1 / 2 : ℝ≥0∞)).toReal = ((1 / 2 : ℝ≥0∞)).toReal := by
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    norm_num
  have hfinite : ((1 / 4 : ℝ≥0∞) / (1 / 2 : ℝ≥0∞)) < ∞ := by
    rw [div_eq_mul_inv]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  exact (ENNReal.toReal_eq_toReal_iff' (ne_of_lt hfinite) (by simp)).mp hreal

/-- The fair-coin outcome law on `Bool`, with `false = tails` and `true = heads`. -/
@[expose]
def pmf : PMF Bool :=
  PMF.ofFintype
    (fun _ ↦ (1 / 2 : ℝ≥0∞))
    (by
      rw [Fintype.sum_bool, ← two_mul]
      simpa [one_div] using ENNReal.mul_inv_cancel (show (2 : ℝ≥0∞) ≠ 0 by norm_num)
        (show (2 : ℝ≥0∞) ≠ ∞ by norm_num))

/-- The `0/1` value map on fair-coin outcomes, with `false = tails` and `true = heads`. -/
@[expose]
def headsValue : Bool → ℝ
  | false => 0
  | true => 1

/-- Each fair-coin outcome has probability `1 / 2`. -/
@[simp] theorem pmf_apply (b : Bool) :
    pmf b = (1 / 2 : ℝ≥0∞) := by
  cases b <;> rfl

/-- The fair-coin `0/1` value at `false` is `0`. -/
@[simp] theorem headsValue_false :
    headsValue false = 0 := rfl

/-- The fair-coin `0/1` value at `true` is `1`. -/
@[simp] theorem headsValue_true :
    headsValue true = 1 := rfl

/-- The induced `PMF ℝ` of the fair-coin `0/1` random variable. -/
@[expose]
def valuePmf : PMF ℝ :=
  PMF.map headsValue pmf

/-- The fair-coin `0/1` random variable takes the value `0` with probability `1 / 2`. -/
@[simp] theorem valuePmf_zero :
    valuePmf 0 = (1 / 2 : ℝ≥0∞) := by
  simp [valuePmf, PMF.map_apply, tsum_fintype]

/-- The fair-coin `0/1` random variable takes the value `1` with probability `1 / 2`. -/
@[simp] theorem valuePmf_one :
    valuePmf 1 = (1 / 2 : ℝ≥0∞) := by
  simp [valuePmf, PMF.map_apply, tsum_fintype]

/-- Away from `0` and `1`, the fair-coin `0/1` random variable has zero mass. -/
theorem valuePmf_eq_zero_of_ne_zero_ne_one {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    valuePmf x = 0 := by
  classical
  simp [valuePmf, PMF.map_apply, tsum_fintype, hx0, hx1]

/-- The fair-coin probability mass function is `1 / 2` at `0` and `1`, and zero elsewhere. -/
theorem valuePmf_apply (x : ℝ) :
    valuePmf x = if x = 0 then (1 / 2 : ℝ≥0∞) else if x = 1 then (1 / 2 : ℝ≥0∞) else 0 := by
  by_cases hx0 : x = 0
  · subst x
    rw [ite_eq_left rfl]
    exact valuePmf_zero
  · by_cases hx1 : x = 1
    · subst x
      rw [ite_eq_right hx0, ite_eq_left rfl]
      exact valuePmf_one
    · simpa only [ite_eq_right hx0, ite_eq_right hx1] using valuePmf_eq_zero_of_ne_zero_ne_one hx0 hx1

/-- The map `headsValue` has law `valuePmf.toMeasure` under the fair-coin outcome law `pmf.toMeasure`.
-/
theorem hasLaw_headsValue :
    ProbabilityTheory.HasLaw headsValue valuePmf.toMeasure pmf.toMeasure where
  aemeasurable := (measurable_of_finite headsValue).aemeasurable
  map_eq := by
    -- `valuePmf` is the pushforward of `pmf` along the measurable map `headsValue`.
    simpa [valuePmf] using (PMF.toMeasure_map headsValue pmf (measurable_of_finite headsValue))

/-- The fair-coin `0/1` random variable `headsValue` has a discrete law under `pmf.toMeasure`. -/
theorem hasDiscreteLaw_headsValue :
    ProbabilityTheory.HasDiscreteLaw pmf.toMeasure headsValue :=
  ProbabilityTheory.hasDiscreteLaw_iff.mpr ⟨valuePmf, hasLaw_headsValue⟩

/-- The canonical discrete probability mass function of `headsValue` is `valuePmf`. -/
theorem headsValue_discretePmf_eq :
    hasDiscreteLaw_headsValue.pmf = valuePmf := by
  -- The two probability mass functions induce the same law of `headsValue`.
  apply PMF.toMeasure_injective
  exact hasDiscreteLaw_headsValue.hasLaw_pmf.map_eq.symm.trans hasLaw_headsValue.map_eq

/-- The measure associated to `valuePmf` is the Bernoulli law `Ber(1, 0, fairProb)`. -/
theorem valuePmf_toMeasure_eq :
    valuePmf.toMeasure = Ber(1, 0, fairProb) := by
  have hpmf : pmf.toMeasure = Ber(true, false, fairProb) := by
    have hfair : (unitInterval.toNNReal fairProb : NNReal) = (1 / 2 : NNReal) := by
      ext
      change ((1 / 2 : ℝ)) = (1 / 2 : ℝ)
      rfl
    have hsymm : (unitInterval.toNNReal (σ fairProb) : NNReal) = (1 / 2 : NNReal) := by
      ext
      change ((1 - (1 / 2 : ℝ))) = (1 / 2 : ℝ)
      norm_num
    rw [PMF.toMeasure_eq_iff_eq_toPMF]
    apply PMF.ext
    intro b
    rw [MeasureTheory.Measure.toPMF_apply, pmf_apply,
      ProbabilityTheory.bernoulliMeasure_apply fairProb (measurableSet_singleton b)]
    cases b <;> simp [hfair, hsymm]
  -- Push the Bernoulli law on `Bool` through the `0/1` value map.
  change (PMF.map headsValue pmf).toMeasure = Ber(1, 0, fairProb)
  rw [← PMF.toMeasure_map headsValue pmf (measurable_of_finite headsValue)]
  rw [hpmf, ProbabilityTheory.map_bernoulliMeasure, headsValue_true, headsValue_false]

/-- The cumulative distribution function of the fair-coin `0/1` law is zero for `x < 0`,
`1 / 2` for `0 ≤ x < 1`, and one for `1 ≤ x`. -/
theorem cdf_valuePmf (x : ℝ) :
    ProbabilityTheory.cdf valuePmf.toMeasure x =
      if x < 0 then 0 else if x < 1 then 1 / 2 else 1 := by
  -- The CDF is the probability of the closed lower interval `(-∞, x]`.
  rw [ProbabilityTheory.cdf_eq_real valuePmf.toMeasure x, valuePmf_toMeasure_eq]
  by_cases hx0 : x < 0
  · have h1 : (1 : ℝ) ∉ Set.Iic x := by
      simp [Set.mem_Iic, not_le.mpr (lt_trans hx0 zero_lt_one)]
    have h0 : (0 : ℝ) ∉ Set.Iic x := by
      simp [Set.mem_Iic, not_le.mpr hx0]
    rw [ite_eq_left hx0]
    -- Below zero, neither atom belongs to the interval.
    exact ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_notMem
      (x := (1 : ℝ)) (y := 0) fairProb measurableSet_Iic h1 h0
  · by_cases hx1 : x < 1
    · have h1 : (1 : ℝ) ∉ Set.Iic x := by
        simp [Set.mem_Iic, not_le.mpr hx1]
      have h0 : (0 : ℝ) ∈ Set.Iic x := by
        simp [Set.mem_Iic, le_of_not_gt hx0]
      rw [ite_eq_right hx0, ite_eq_left hx1]
      -- Between zero and one, only the atom at zero belongs to the interval.
      calc
        Ber(1, 0, fairProb).real (Set.Iic x) = 1 - (fairProb : ℝ) :=
          ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem
            (x := (1 : ℝ)) (y := 0) fairProb measurableSet_Iic h1 h0
        _ = 1 / 2 := by
          rw [coe_fairProb]
          norm_num
    · have h1 : (1 : ℝ) ∈ Set.Iic x := by
        simp [Set.mem_Iic, le_of_not_gt hx1]
      have h0 : (0 : ℝ) ∈ Set.Iic x := by
        simp [Set.mem_Iic, le_of_not_gt hx0]
      rw [ite_eq_right hx0, ite_eq_right hx1]
      -- At and above one, both atoms belong to the interval.
      exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_mem
        (x := (1 : ℝ)) (y := 0) fairProb measurableSet_Iic h1 h0

/-- The integral of the identity under the real fair-coin law is `1 / 2`. -/
theorem integral_valuePmf :
    ∫ x : ℝ, x ∂valuePmf.toMeasure = 1 / 2 := by
  rw [valuePmf_toMeasure_eq]
  calc
    ∫ z : ℝ, z ∂Ber(1, 0, fairProb) =
        (fairProb : ℝ) * 1 + (1 - (fairProb : ℝ)) * 0 := by
      simpa [smul_eq_mul] using
        (ProbabilityTheory.integral_bernoulliMeasure
          (x := (1 : ℝ)) (y := 0) fairProb (f := fun z : ℝ ↦ z))
    _ = 1 / 2 := by
      rw [coe_fairProb]
      norm_num

/-- The expected value of the fair-coin `0/1` random variable `headsValue` under the outcome law
`pmf.toMeasure` is `1 / 2`. -/
theorem expectation_headsValue :
    pmf.toMeasure[headsValue] = 1 / 2 := by
  rw [hasLaw_headsValue.integral_eq]
  exact integral_valuePmf

/-- The fair-coin tails indicator takes value `1` at `false` (tails) and `0` at `true` (heads). -/
@[expose]
def tailsValue : Bool → ℝ
  | false => 1
  | true => 0

/-- Under the fair-coin outcome law `pmf.toMeasure`, the tails indicator has the same law
`valuePmf.toMeasure` as the heads indicator. -/
theorem hasLaw_tailsValue :
    ProbabilityTheory.HasLaw tailsValue valuePmf.toMeasure pmf.toMeasure where
  aemeasurable := (measurable_of_finite tailsValue).aemeasurable
  map_eq := by
    rw [PMF.toMeasure_map tailsValue pmf (measurable_of_finite tailsValue), PMF.toMeasure_inj]
    apply PMF.ext
    intro x
    simp only [valuePmf, PMF.map_apply, tsum_fintype, Fintype.sum_bool, headsValue_false,
      headsValue_true, tailsValue, pmf_apply]
    exact add_comm _ _

/-- The heads and tails indicators are identically distributed under the same fair-coin
outcome law `pmf.toMeasure`. -/
theorem headsValue_identDistrib_tailsValue :
    ProbabilityTheory.IdentDistrib headsValue tailsValue pmf.toMeasure pmf.toMeasure :=
  hasLaw_headsValue.identDistrib hasLaw_tailsValue

/-- The heads and tails indicators differ as functions `Bool → ℝ`, since their values at
`false` are `0` and `1`, respectively. -/
theorem headsValue_ne_tailsValue : headsValue ≠ tailsValue := by
  intro h
  have hfalse := congrFun h false
  simp [tailsValue] at hfalse

end FairCoin
