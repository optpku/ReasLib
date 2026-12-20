/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Differences of independent Poisson counts

The integer-valued difference of two independent Poisson counts has a law
given by the pushforward of the product under subtraction, or by convolution
with the reflected second law. For equal rate `r`, the mass at zero is the
sum of the squared Poisson masses, which equals `exp (-2r) I₀(2r)`. It can
also be expressed as a sum of even-count Poisson masses of rate `2r`
weighted by normalized central binomial coefficients.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17
  for the Bessel expression in the Poissonized random walk.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

/-- The probability mass function of the integer difference of two independent Poisson
counts, with rates `a` for the first count and `b` for the second. -/
@[expose] def poissonDifferencePMF (a b : ℝ≥0) : PMF ℤ :=
  (poissonMeasure a).toPMF.bind fun n ↦
    (poissonMeasure b).toPMF.map fun m : ℕ ↦ (n : ℤ) - m

/-- The real mass at zero of the difference of two independent Poisson counts of rate `r`. -/
@[expose] def poissonDifferenceZeroMass (r : ℝ≥0) : ℝ :=
  (poissonDifferencePMF r r).toMeasure.real {0}

private abbrev poissonMass (r : ℝ≥0) (n : ℕ) : ℝ :=
  (poissonMeasure r).real {n}

/-- The zero event for `(n : ℤ) - m` is exactly the diagonal
condition `m = n`. -/
private lemma zero_eq_natCastSub_iff {m n : ℕ} :
    (0 : ℤ) = (n : ℤ) - m ↔ m = n := by
  constructor
  · intro h
    have hsub : (n : ℤ) - m = 0 := by simpa using h.symm
    have hcast : (n : ℤ) = m := sub_eq_zero.mp hsub
    exact (Int.ofNat.inj hcast).symm
  · intro h
    subst h
    simp

/-- After mapping a Poisson law by `m ↦ (n : ℤ) - m`, the mass at
`0` comes only from the diagonal term `m = n`. -/
private lemma poissonDifferenceMap_zero_apply (lam : ℝ≥0) (n : ℕ) :
    ((poissonMeasure lam).toPMF).map (fun m : ℕ ↦ (n : ℤ) - m) 0 = (poissonMeasure lam).toPMF n := by
  -- Proof comment: `PMF.map_apply` rewrites the pushed-forward mass as a sum over the fiber of `0`.
  rw [PMF.map_apply]
  -- Proof comment: `0 = (n : ℤ) - m` forces `m = n`, so the fiber is the singleton `{n}`.
  refine (tsum_eq_single n ?_).trans ?_
  · intro m hm
    by_cases hzero : 0 = (n : ℤ) - m
    · exact (hm (zero_eq_natCastSub_iff.mp hzero)).elim
    · simp [hzero]
  · simp

/-- The probability that two independent Poisson counts of rate `r` agree is the sum of
the squares of their singleton masses. -/
theorem poissonDifferenceZeroMass_eq_tsum (r : ℝ≥0) :
    poissonDifferenceZeroMass r =
      ∑' n : ℕ, (poissonMeasure r).real {n} * (poissonMeasure r).real {n} := by
  rw [poissonDifferenceZeroMass, Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    poissonDifferencePMF, PMF.bind_apply, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun n ↦ ?_
    rw [poissonDifferenceMap_zero_apply, ENNReal.toReal_mul, Measure.toPMF_apply]
    rfl
  · intro n
    exact ENNReal.mul_ne_top ((poissonMeasure r).toPMF.apply_ne_top n)
      (((poissonMeasure r).toPMF.map fun m : ℕ ↦ (n : ℤ) - m).apply_ne_top 0)

/-- The diagonal square series of a Poisson law is exactly the
modified-Bessel expression with argument `2 * λ`. -/
private lemma poissonSquareSeries_eq_exp_mul_modifiedBesselI0 (lam : ℝ≥0) :
    (∑' n : ℕ, poissonMass lam n * poissonMass lam n) =
      Real.exp (-((2 : ℝ) * lam)) * I₀ ((2 : ℝ) * lam) := by
  -- Proof comment: unfold `I₀`, pull out the common exponential factor, and then compare the
  -- coefficients termwise with the square of the Poisson mass.
  rw [modifiedBesselI0_eq_tsum]
  have hExp : Real.exp (-↑lam) * Real.exp (-↑lam) = Real.exp (-((2 : ℝ) * lam)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hHalf : (((2 : ℝ) * lam : ℝ) / 2) = (lam : ℝ) := by ring
  calc
    ∑' n : ℕ, poissonMass lam n * poissonMass lam n
      = ∑' n : ℕ,
          Real.exp (-((2 : ℝ) * lam)) *
            (((((2 : ℝ) * lam : ℝ) / 2) ^ (2 * n)) / ((Nat.factorial n : ℝ) ^ (2 : ℕ))) := by
              refine tsum_congr fun n => ?_
              simp only [poissonMass, poissonMeasure_real_singleton]
              rw [hHalf, ← hExp]
              ring_nf
    _ = Real.exp (-((2 : ℝ) * lam)) *
          ∑' n : ℕ,
            ((((2 : ℝ) * lam : ℝ) / 2) ^ (2 * n)) / ((Nat.factorial n : ℝ) ^ (2 : ℕ)) := by
              rw [← tsum_mul_left]

/-- The mass at zero of the difference of two independent Poisson counts of rate `r`
is `exp (-2r) I₀(2r)`. -/
theorem poissonDifferenceZeroMass_eq_bessel (r : ℝ≥0) :
    poissonDifferenceZeroMass r = Real.exp (-(2 * (r : ℝ))) * I₀ (2 * (r : ℝ)) := by
  rw [poissonDifferenceZeroMass_eq_tsum]
  exact poissonSquareSeries_eq_exp_mul_modifiedBesselI0 r

/-- Squaring a Poisson mass at rate `λ` rewrites it as an even
Poisson mass at rate `2 λ` times the central-binomial factor. -/
private lemma poissonSquareTerm_eq_evenPoissonCentralBinomial
    (lam : ℝ≥0) (n : ℕ) :
    poissonMass lam n * poissonMass lam n =
      poissonMass (2 * lam) (2 * n) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
  -- Proof comment: separate the common exponential factor and then rewrite the remaining
  -- factorial ratio through the central binomial coefficient.
  have hExp : Real.exp (-↑lam) * Real.exp (-↑lam) = Real.exp (-((2 : ℝ) * lam)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hChoose' :
      (Nat.choose (2 * n) n : ℝ) =
        (Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) * (Nat.factorial n : ℝ)) := by
    have hFact : ((Nat.factorial n : ℝ) * (Nat.factorial n : ℝ)) ≠ 0 := by positivity
    apply (eq_div_iff hFact).2
    have hChooseNat :
        ((n + n).choose n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) =
          (Nat.factorial (n + n) : ℝ) := by
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n n
    ring_nf at hChooseNat ⊢
    simpa [two_mul] using hChooseNat
  have hPowMul :
      (((2 : ℝ) * lam : ℝ) ^ (2 * n)) = (4 : ℝ) ^ n * (lam : ℝ) ^ (2 * n) := by
    rw [mul_pow]
    have hTwoPow : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, pow_mul]
    rw [hTwoPow]
  have hPowSplit :
      (lam : ℝ) ^ (2 * n) = (lam : ℝ) ^ n * (lam : ℝ) ^ n := by
    rw [← pow_add]
    congr 1
    ring
  have hPowMul' :
      ((↑(2 * lam) : ℝ) ^ (2 * n)) = (4 : ℝ) ^ n * (lam : ℝ) ^ (2 * n) := by
    simpa [NNReal.coe_mul] using hPowMul
  have hExp' : Real.exp (-↑(2 * lam)) = Real.exp (-↑lam) * Real.exp (-↑lam) := by
    simpa [NNReal.coe_mul] using hExp.symm
  simp only [poissonMass, poissonMeasure_real_singleton]
  rw [hChoose', hPowMul', hPowSplit, hExp']
  field_simp

/-- The mass at zero of the difference of two independent Poisson counts of rate `r`
is a sum over the even counts of a Poisson law of rate `2r`, weighted by the normalized
central binomial coefficients. -/
theorem poissonDifferenceZeroMass_eq_evenSeries (r : ℝ≥0) :
    poissonDifferenceZeroMass r =
      ∑' n : ℕ, (poissonMeasure (2 * r)).real {2 * n} *
        ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
  rw [poissonDifferenceZeroMass_eq_tsum]
  exact tsum_congr (poissonSquareTerm_eq_evenPoissonCentralBinomial r)

/-- The probability law of the difference of independent Poisson counts with rates `a` and `b`. -/
@[expose] def poissonDifferenceLaw (a b : ℝ≥0) : ProbabilityMeasure ℤ :=
  ⟨(poissonDifferencePMF a b).toMeasure, inferInstance⟩

/-- The increment over elapsed time `t` of the continuous-time symmetric random walk, given by
the difference of independent Poisson counts of rate `t / 2` in each direction. -/
@[expose] def symmetricPoissonDifferenceLaw (t : ℝ≥0) : ProbabilityMeasure ℤ :=
  poissonDifferenceLaw (t / 2) (t / 2)

/-- The difference of independent Poisson counts is the pushforward of their product law
under integer subtraction. -/
theorem poissonDifferenceLaw_eq_map_prod (a b : ℝ≥0) :
    (poissonDifferenceLaw a b : Measure ℤ) =
      Measure.map (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2)
        ((poissonMeasure a).prod (poissonMeasure b)) := by
  classical
  refine Measure.ext_of_singleton fun z ↦ ?_
  let sub : ℕ × ℕ → ℤ := fun p ↦ (p.1 : ℤ) - p.2
  have hsub : Measurable sub := measurable_of_countable _
  have hz : MeasurableSet ({z} : Set ℤ) := measurableSet_singleton z
  change ((poissonMeasure a).toPMF.bind fun n ↦
    (poissonMeasure b).toPMF.map fun m : ℕ ↦ (n : ℤ) - m).toMeasure {z} =
      Measure.map sub ((poissonMeasure a).prod (poissonMeasure b)) {z}
  rw [PMF.toMeasure_bind_apply _ _ _ hz, Measure.map_apply hsub hz,
    Measure.prod_apply (measurableSet_preimage hsub hz), lintegral_countable']
  refine tsum_congr fun n ↦ ?_
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) hz,
    Measure.toPMF_toMeasure, Measure.toPMF_apply]
  exact mul_comm _ _

/-- The difference of independent Poisson counts with rates `a` and `b` is the convolution of
the integer-cast first law and the reflected second law. -/
theorem poissonDifferenceLaw_eq_conv
    (a b : ℝ≥0) :
    (poissonDifferenceLaw a b : Measure ℤ) =
      (poissonMeasure a).map (fun n : ℕ ↦ (n : ℤ)) ∗
        ((poissonMeasure b).map (fun n : ℕ ↦ -(n : ℤ))) := by
  -- Proof comment: rewrite `(n, m) ↦ n - m` as addition after mapping the product measure through
  -- `(n, m) ↦ ((n : ℤ), -(m : ℤ))`, then unfold additive convolution.
  rw [poissonDifferenceLaw_eq_map_prod]
  calc
    Measure.map (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2)
        ((poissonMeasure a).prod (poissonMeasure b)) =
      Measure.map (fun p : ℤ × ℤ ↦ p.1 + p.2)
        (((poissonMeasure a).prod (poissonMeasure b)).map
          (Prod.map (fun n : ℕ ↦ (n : ℤ)) (fun n : ℕ ↦ -(n : ℤ)))) := by
            rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
            congr 1
    _ =
      Measure.map (fun p : ℤ × ℤ ↦ p.1 + p.2)
        (((poissonMeasure a).map (fun n : ℕ ↦ (n : ℤ))).prod
          ((poissonMeasure b).map (fun n : ℕ ↦ -(n : ℤ)))) := by
            congr 1
            simpa using
              (Measure.map_prod_map
                (μa := poissonMeasure a) (μc := poissonMeasure b)
                (f := fun n : ℕ ↦ (n : ℤ))
                (g := fun n : ℕ ↦ -(n : ℤ))
                (by fun_prop) (by fun_prop)).symm
    _ =
      (poissonMeasure a).map (fun n : ℕ ↦ (n : ℤ)) ∗
        ((poissonMeasure b).map (fun n : ℕ ↦ -(n : ℤ))) := by
          rfl

end ProbabilityTheory
