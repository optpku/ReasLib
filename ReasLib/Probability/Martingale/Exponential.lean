/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PartialSum.Filtration
public import ReasLib.Probability.Moments.MGF
public import Mathlib.Probability.Martingale.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential martingales for partial sums

The Cramér–Lundberg process exponentiates a tilted partial sum and subtracts one
copy of the cumulant-generating function per increment in the exponent. For
independent, identically distributed increments with the requisite exponential
moments, the resulting process is a martingale in the partial-sum filtration.

If the increment law is nonconstant and the tilt is nonzero in the interval
of finite exponential moments, the square-root expectations decay geometrically.
The resulting summable tail bounds give almost sure convergence to zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 10.
-/

public section

open MeasureTheory Filter
open scoped BigOperators ProbabilityTheory Topology ENNReal

namespace ProbabilityTheory

universe u

noncomputable section

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The exponential martingale process attached to the increment sequence `Y` and parameter `θ`,
normalized at each time by the cumulant-generating function `cgf (Y 0) μ` at `θ`. -/
@[expose] def expPartialSum (Y : ℕ → Ω → ℝ) (μ : Measure Ω) (θ : ℝ) : ℕ → Ω → ℝ :=
  fun n ω ↦
    Real.exp
      (θ * partialSum Y n ω - (n : ℝ) * cgf (Y 0) μ θ)

/-- The Cramér–Lundberg process `Z_n^θ` is the cumulant-normalized exponential tilt of the partial sums. -/
@[simp]
theorem expPartialSum_apply (Y : ℕ → Ω → ℝ) (μ : Measure Ω) (θ : ℝ)
    (n : ℕ) (ω : Ω) :
    expPartialSum Y μ θ n ω =
      Real.exp (θ * partialSum Y n ω - (n : ℝ) * cgf (Y 0) μ θ) :=
  rfl

/-- The normalized exponential increment factors of the Cramér-Lundberg exponential process. -/
@[expose] def expPartialSumFactors (Y : ℕ → Ω → ℝ) (μ : Measure Ω) (θ : ℝ) :
    ℕ → Ω → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun ω ↦ Real.exp (θ * Y n ω - cgf (Y 0) μ θ)

/-- The initial factor of the normalized exponential increment family is one. -/
@[simp] theorem expPartialSumFactors_zero (Y : ℕ → Ω → ℝ) (μ : Measure Ω) (θ : ℝ) (ω : Ω) :
    expPartialSumFactors Y μ θ 0 ω = 1 :=
  rfl

/-- The factor at time `n + 1` is the normalized exponential tilt of increment `Y n`. -/
@[simp] theorem expPartialSumFactors_succ (Y : ℕ → Ω → ℝ) (μ : Measure Ω) (θ : ℝ)
    (n : ℕ) (ω : Ω) :
    expPartialSumFactors Y μ θ (n + 1) ω = Real.exp (θ * Y n ω - cgf (Y 0) μ θ) :=
  rfl

/-- One step of the Cramér-Lundberg exponential process factors into
the current value and the fresh normalized exponential increment. -/
theorem expPartialSum_succ
    (Y : ℕ → Ω → ℝ) (μ : Measure Ω) (θ : ℝ) (n : ℕ) (ω : Ω) :
    expPartialSum Y μ θ (n + 1) ω =
      expPartialSum Y μ θ n ω *
        Real.exp (θ * Y n ω - cgf (Y 0) μ θ) := by
  let c : ℝ := cgf (Y 0) μ θ
  have hsum : partialSum Y (n + 1) ω = partialSum Y n ω + Y n ω := by
    rw [partialSum_apply, partialSum_apply]
    simpa using (Finset.sum_range_succ (fun i : ℕ ↦ Y i ω) n)
  -- Rewrite the exponent at time `n + 1` into the past contribution plus the fresh increment.
  rw [expPartialSum_apply, expPartialSum_apply, hsum, Nat.cast_add, Nat.cast_one]
  have hsplit :
      θ * (partialSum Y n ω + Y n ω) - ((n : ℝ) + 1) * c =
        (θ * partialSum Y n ω - (n : ℝ) * c) + (θ * Y n ω - c) := by
    ring
  rw [hsplit, Real.exp_add]

variable {μ : Measure Ω}
variable {Y : ℕ → Ω → ℝ}
variable (hY_meas : ∀ n, Measurable (Y n))
variable {δ : ℝ}

/-- Each stage of the Cramér-Lundberg exponential process is strongly
measurable because it is obtained from the corresponding partial sum by affine transformation and
`Real.exp`. -/
theorem stronglyMeasurable_expPartialSum
    (hYmeas : ∀ n, Measurable (Y n)) (θ : ℝ) :
    ∀ n, StronglyMeasurable (expPartialSum Y μ θ n) := by
  intro n
  -- The stage `Z_n^θ` is a measurable transform of the partial sum `partialSum Y n`.
  have hmeas :
      Measurable (fun x : ℝ ↦ Real.exp (θ * x - (n : ℝ) * cgf (Y 0) μ θ)) := by
    fun_prop
  exact (Measurable.comp hmeas (partialSum_measurable Y hYmeas n)).stronglyMeasurable

variable [IsProbabilityMeasure μ]

/-- The exponential moment of the partial sum `partialSum Y n`
factorizes as the exponential of `n * cgf (Y 0) μ a`. -/
theorem integral_exp_partialSum {a : ℝ}
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_exp_int : Integrable (fun ω ↦ Real.exp (a * Y 0 ω)) μ)
    (n : ℕ) :
    μ[fun ω ↦ Real.exp (a * partialSum Y n ω)] = Real.exp ((n : ℝ) * cgf (Y 0) μ a) := by
  cases n with
  | zero =>
      -- The empty partial sum is `0`, so the exponential moment is `1 = exp 0`.
      simp [partialSum, ProbabilityTheory.cgf]
  | succ n =>
      have hsum_mgf :
          mgf (partialSum Y (n + 1)) μ a = mgf (Y 0) μ a ^ (Finset.range (n + 1)).card := by
        rw [show partialSum Y (n + 1) = ∑ i ∈ Finset.range (n + 1), Y i by
          ext ω
          simp [partialSum_apply]]
        exact ProbabilityTheory.mgf_sum_of_identDistrib₀ (X := Y) (s := Finset.range (n + 1))
          (j := 0) (fun i ↦ (hY_ident i).aemeasurable_fst) hY_indep
          (by
            intro i hi j hj
            exact (hY_ident i).trans ((hY_ident j).symm))
          (by simp) a
      -- Replace the common mgf by `exp (cgf ...)` and simplify the resulting power.
      calc
        μ[fun ω ↦ Real.exp (a * partialSum Y (n + 1) ω)] = mgf (partialSum Y (n + 1)) μ a := by
          rfl
        _ = mgf (Y 0) μ a ^ (Finset.range (n + 1)).card := hsum_mgf
        _ = (Real.exp (cgf (Y 0) μ a)) ^ (Finset.range (n + 1)).card := by
          rw [← ProbabilityTheory.exp_cgf (X := Y 0) (μ := μ) (t := a) (hX := hY_exp_int)]
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * cgf (Y 0) μ a) := by
          rw [Finset.card_range, Real.exp_nat_mul]

/-- Each fresh normalized exponential factor has expectation `1`. -/
private theorem cramerLundbergFreshFactor_expectation_one {θ : ℝ}
    (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_exp_int : Integrable (fun ω ↦ Real.exp (θ * Y 0 ω)) μ) :
    ∀ n, μ[fun ω ↦ Real.exp (θ * Y n ω - cgf (Y 0) μ θ)] = 1 := by
  intro n
  calc
    μ[fun ω ↦ Real.exp (θ * Y n ω - cgf (Y 0) μ θ)] =
        Real.exp (-cgf (Y 0) μ θ) * μ[fun ω ↦ Real.exp (θ * Y n ω)] := by
          have hrepr :
              (fun ω ↦ Real.exp (θ * Y n ω - cgf (Y 0) μ θ)) =
                fun ω ↦ Real.exp (-cgf (Y 0) μ θ) * Real.exp (θ * Y n ω) := by
            funext ω
            rw [sub_eq_add_neg, Real.exp_add]
            ring
          rw [hrepr, integral_const_mul]
    _ = Real.exp (-cgf (Y 0) μ θ) * mgf (Y n) μ θ := by
          rfl
    _ = Real.exp (-cgf (Y 0) μ θ) * mgf (Y 0) μ θ := by
          rw [mgf_congr_of_identDistrib (Y n) (Y 0) (hY_ident n) θ]
    _ = 1 := by
          rw [← exp_cgf (X := Y 0) (μ := μ) hY_exp_int, ← Real.exp_add]
          simp

/-- The fresh normalized exponential factor has conditional
expectation `1` with respect to the past partial-sum filtration. -/
private theorem cramerLundbergFreshFactor_condExp_ae_eq_one {θ : ℝ}
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_exp_int : Integrable (fun ω ↦ Real.exp (θ * Y 0 ω)) μ) :
    ∀ n, μ[(fun ω ↦ Real.exp (θ * Y n ω - cgf (Y 0) μ θ)) | (Filtration.natural (partialSum Y)
        (fun j ↦ (partialSum_measurable Y hY_meas j).stronglyMeasurable)) n] =ᵐ[μ] fun _ ↦ 1 := by
  let ℱ := Filtration.natural (partialSum Y)
    (fun j ↦ (partialSum_measurable Y hY_meas j).stronglyMeasurable)
  let ℱinc : Filtration ℕ ‹MeasurableSpace Ω› :=
    Filtration.natural Y (fun k ↦ (hY_meas k).stronglyMeasurable)
  intro n
  cases n with
  | zero =>
      have hbot :
          μ[(fun ω ↦ Real.exp (θ * Y 0 ω - cgf (Y 0) μ θ)) | ℱ 0] =ᵐ[μ]
            fun _ ↦ μ[fun ω ↦ Real.exp (θ * Y 0 ω - cgf (Y 0) μ θ)] := by
        rw [show ℱ 0 = ⊥ from natural_partialSum_zero hY_meas]
        exact Filter.EventuallyEq.of_eq
          (MeasureTheory.condExp_bot (μ := μ) (fun ω ↦ Real.exp (θ * Y 0 ω - cgf (Y 0) μ θ)))
      exact hbot.trans <| Filter.Eventually.of_forall fun _ ↦
        cramerLundbergFreshFactor_expectation_one (Y := Y) (μ := μ) hY_ident hY_exp_int 0
  | succ k =>
      have hFactorSm :
          StronglyMeasurable[MeasurableSpace.comap (Y (k + 1)) (borel ℝ)]
            (fun ω ↦ Real.exp (θ * Y (k + 1) ω - cgf (Y 0) μ θ)) := by
        have hmap : Measurable (fun x : ℝ ↦ Real.exp (θ * x - cgf (Y 0) μ θ)) := by
          fun_prop
        exact (hmap.comp (comap_measurable (Y (k + 1)))).stronglyMeasurable
      have hIndep :
          Indep (MeasurableSpace.comap (Y (k + 1)) (borel ℝ)) (ℱinc k) μ :=
        ProbabilityTheory.iIndepFun.indep_comap_natural_of_lt
          (f := Y) (hf := fun j ↦ (hY_meas j).stronglyMeasurable) hY_indep (Nat.lt_succ_self k)
      have hnat :
          μ[(fun ω ↦ Real.exp (θ * Y (k + 1) ω - cgf (Y 0) μ θ)) | ℱinc k] =ᵐ[μ]
            fun _ ↦ μ[fun ω ↦ Real.exp (θ * Y (k + 1) ω - cgf (Y 0) μ θ)] := by
        simpa [ℱinc] using
          (MeasureTheory.condExp_indep_eq
            ((hY_meas (k + 1)).comap_le)
            (Filtration.le _ _) hFactorSm hIndep :
              μ[(fun ω ↦ Real.exp (θ * Y (k + 1) ω - cgf (Y 0) μ θ)) | ℱinc k] =ᵐ[μ]
                fun _ ↦ μ[fun ω ↦ Real.exp (θ * Y (k + 1) ω - cgf (Y 0) μ θ)])
      have hpast :
          μ[(fun ω ↦ Real.exp (θ * Y (k + 1) ω - cgf (Y 0) μ θ)) | ℱ (k + 1)] =ᵐ[μ]
            fun _ ↦ μ[fun ω ↦ Real.exp (θ * Y (k + 1) ω - cgf (Y 0) μ θ)] := by
        rw [show ℱ (k + 1) = ℱinc k from natural_partialSum_succ hY_meas k]
        exact hnat
      exact hpast.trans <| Filter.Eventually.of_forall fun _ ↦
        cramerLundbergFreshFactor_expectation_one (Y := Y) (μ := μ) hY_ident hY_exp_int (k + 1)

/-- Every stage of the exponential process has expectation `1`. -/
theorem integral_expPartialSum {θ : ℝ}
    (_hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_exp_int : Integrable (fun ω ↦ Real.exp (θ * Y 0 ω)) μ) :
    ∀ n, μ[expPartialSum Y μ θ n] = 1 := by
  intro n
  calc
    μ[expPartialSum Y μ θ n] =
        Real.exp (-(n : ℝ) * cgf (Y 0) μ θ) *
          μ[fun ω ↦ Real.exp (θ * partialSum Y n ω)] := by
          have hrepr :
              expPartialSum Y μ θ n =
                fun ω ↦
                  Real.exp (-(n : ℝ) * cgf (Y 0) μ θ) *
                    Real.exp (θ * partialSum Y n ω) := by
            funext ω
            rw [expPartialSum_apply, sub_eq_add_neg, Real.exp_add, neg_mul, mul_comm]
          rw [hrepr, integral_const_mul]
    _ = Real.exp (-(n : ℝ) * cgf (Y 0) μ θ) *
          Real.exp ((n : ℝ) * cgf (Y 0) μ θ) := by
          rw [integral_exp_partialSum (Y := Y) (μ := μ) hY_indep hY_ident
            hY_exp_int n]
    _ = 1 := by
          rw [← Real.exp_add]
          simp [neg_mul]

/-- Every stage of the Cramér-Lundberg exponential process is
integrable because its expectation is the finite constant `1`. -/
private theorem cramerLundbergExponentialProcess_integrable {θ : ℝ}
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_exp_int : Integrable (fun ω ↦ Real.exp (θ * Y 0 ω)) μ) :
    ∀ n, Integrable (expPartialSum Y μ θ n) μ := by
  intro n
  -- The explicit expectation formula shows that `∫ Z_n = 1`, which forces integrability.
  exact integrable_of_integral_eq_one <|
    integral_expPartialSum (Y := Y) (μ := μ) hY_meas
      hY_indep hY_ident hY_exp_int n

/-- The one-step conditional expectation of the exponential process
returns the previous stage. -/
private theorem cramerLundbergExponentialProcess_condExp_succ {θ : ℝ}
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_exp_int : Integrable (fun ω ↦ Real.exp (θ * Y 0 ω)) μ) :
    ∀ n,
      μ[expPartialSum Y μ θ (n + 1) | (Filtration.natural (partialSum Y)
        (fun j ↦ (partialSum_measurable Y hY_meas j).stronglyMeasurable)) n] =ᵐ[μ]
        expPartialSum Y μ θ n := by
  let ℱ := Filtration.natural (partialSum Y)
    (fun j ↦ (partialSum_measurable Y hY_meas j).stronglyMeasurable)
  have hSadapt : StronglyAdapted ℱ (partialSum Y) := by
    exact Filtration.stronglyAdapted_natural (fun j ↦ (partialSum_measurable Y hY_meas j).stronglyMeasurable)
  intro n
  have hZmeas :
      StronglyMeasurable[ℱ n] (expPartialSum Y μ θ n) := by
    have hSn : Measurable[ℱ n] (partialSum Y n) := (hSadapt n).measurable
    have hmap :
        Measurable (fun x : ℝ ↦ Real.exp (θ * x - (n : ℝ) * cgf (Y 0) μ θ)) := by
      fun_prop
    -- The time-`n` stage is a measurable transform of the time-`n` partial sum.
    exact (hmap.comp hSn).stronglyMeasurable
  have hFactorInt :
      Integrable (fun ω ↦ Real.exp (θ * Y n ω - cgf (Y 0) μ θ)) μ := by
    exact integrable_of_integral_eq_one <|
      cramerLundbergFreshFactor_expectation_one (Y := Y) (μ := μ) hY_ident hY_exp_int n
  have hProdInt :
      Integrable
        (fun ω ↦
          Real.exp (θ * Y n ω - cgf (Y 0) μ θ) *
            expPartialSum Y μ θ n ω) μ := by
    have hNextInt :
        Integrable (expPartialSum Y μ θ (n + 1)) μ :=
      cramerLundbergExponentialProcess_integrable (Y := Y) (μ := μ) hY_meas hY_indep hY_ident
        hY_exp_int (n + 1)
    -- Rewrite the product as the next stage `Z_{n+1}`.
    refine hNextInt.congr ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [expPartialSum_succ, mul_comm]
  have hFactorCond :
      ∀ n, μ[(fun ω ↦ Real.exp (θ * Y n ω - cgf (Y 0) μ θ)) | ℱ n] =ᵐ[μ] fun _ ↦ 1 :=
    cramerLundbergFreshFactor_condExp_ae_eq_one (Y := Y) (μ := μ) (θ := θ) hY_meas hY_indep
      hY_ident hY_exp_int
  -- Pull the past factor `Z_n` out of the conditional expectation and replace the fresh factor by
  -- its conditional mean `1`.
  calc
    μ[expPartialSum Y μ θ (n + 1) | ℱ n] =ᵐ[μ]
        μ[(fun ω ↦
            Real.exp (θ * Y n ω - cgf (Y 0) μ θ) *
              expPartialSum Y μ θ n ω) | ℱ n] := by
          refine condExp_congr_ae ?_
          exact Filter.Eventually.of_forall fun ω ↦ by
            rw [expPartialSum_succ, mul_comm]
    _ =ᵐ[μ]
        μ[(fun ω ↦ Real.exp (θ * Y n ω - cgf (Y 0) μ θ)) | ℱ n] *
          expPartialSum Y μ θ n := by
          exact condExp_mul_of_stronglyMeasurable_right hZmeas hProdInt hFactorInt
    _ =ᵐ[μ]
        (fun _ ↦ (1 : ℝ)) * expPartialSum Y μ θ n := by
          exact (hFactorCond n).mul Filter.EventuallyEq.rfl
    _ =ᵐ[μ] expPartialSum Y μ θ n := by
          exact Filter.Eventually.of_forall fun _ ↦ by simp

/-- For measurable i.i.d. increments, the normalized exponential partial sums at a parameter
`θ` in the exponential-moment interval form a martingale for the natural filtration of the
partial sums. -/
theorem expPartialSum_martingale {θ : ℝ}
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_exp_int : Integrable (fun ω ↦ Real.exp (θ * Y 0 ω)) μ)
    (_hθ : θ ∈ Set.Ioo (-δ) δ) :
    Martingale (expPartialSum Y μ θ) (Filtration.natural (partialSum Y)
        (fun j ↦ (partialSum_measurable Y hY_meas j).stronglyMeasurable)) μ := by
  let ℱ := Filtration.natural (partialSum Y)
    (fun j ↦ (partialSum_measurable Y hY_meas j).stronglyMeasurable)
  have hSadapt : StronglyAdapted ℱ (partialSum Y) := by
    exact Filtration.stronglyAdapted_natural (fun j ↦ (partialSum_measurable Y hY_meas j).stronglyMeasurable)
  have hZadapt : StronglyAdapted ℱ (expPartialSum Y μ θ) := by
    intro n
    have hSn : Measurable[ℱ n] (partialSum Y n) := (hSadapt n).measurable
    have hmap :
        Measurable (fun x : ℝ ↦ Real.exp (θ * x - (n : ℝ) * cgf (Y 0) μ θ)) := by
      fun_prop
    -- Each stage `Z_n` is a measurable transform of the time-`n` partial sum.
    exact (hmap.comp hSn).stronglyMeasurable
  have hZint :
      ∀ n, Integrable (expPartialSum Y μ θ n) μ :=
    cramerLundbergExponentialProcess_integrable (Y := Y) (μ := μ) hY_meas
      hY_indep hY_ident hY_exp_int
  have hCondStep :
      ∀ n,
        μ[expPartialSum Y μ θ (n + 1) | ℱ n] =ᵐ[μ]
          expPartialSum Y μ θ n :=
    cramerLundbergExponentialProcess_condExp_succ (Y := Y) (μ := μ) (θ := θ) hY_meas hY_indep
      hY_ident hY_exp_int
  -- Apply the one-step martingale criterion once the conditional expectation bridge is packaged.
  refine martingale_nat hZadapt hZint ?_
  intro n
  simpa using (hCondStep n).symm

/-- Strict convexity at the midpoint of `0` and `θ` gives the negative
gap needed for geometric decay of `E[√(Z_n^θ)]`. -/
private theorem cgfHalfGap_neg {θ : ℝ}
    (hY_not_ae_const : ¬ ∃ c : ℝ, Y 0 =ᵐ[μ] fun _ ↦ c)
    (hY_exp_int : ∀ ϑ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (ϑ * Y 0 ω)) μ)
    (hθ : θ ∈ Set.Ioo (-δ) δ) (hθ_ne : θ ≠ 0) :
    cgf (Y 0) μ (θ / 2) - cgf (Y 0) μ θ / 2 < 0 := by
  have hzero : (0 : ℝ) ∈ Set.Ioo (-δ) δ := by
    constructor <;> linarith [hθ.1, hθ.2]
  have hsc := cgf_strictConvexOn_Ioo (X := Y 0) (μ := μ) (δ := δ)
    hY_not_ae_const hY_exp_int
  have hmid_lt :
      cgf (Y 0) μ ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * θ) <
        (1 / 2 : ℝ) * cgf (Y 0) μ 0 + (1 / 2 : ℝ) * cgf (Y 0) μ θ := by
    -- Evaluate strict convexity at the midpoint of `0` and `θ`.
    refine hsc.2 hzero hθ ?_ (by norm_num) (by norm_num) (by ring)
    simpa using hθ_ne.symm
  have hzero_cgf : cgf (Y 0) μ 0 = 0 := by
    simp [ProbabilityTheory.cgf]
  have hmid_eq : ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * θ) = θ / 2 := by
    ring
  have hrhs_eq :
      (1 / 2 : ℝ) * cgf (Y 0) μ 0 + (1 / 2 : ℝ) * cgf (Y 0) μ θ =
        cgf (Y 0) μ θ / 2 := by
    rw [hzero_cgf]
    ring
  rw [hmid_eq, hrhs_eq] at hmid_lt
  linarith

/-- The square-root moment of the Cramér-Lundberg process is an
explicit geometric term whose exponent is the strict-convexity gap from the midpoint estimate. -/
theorem integral_sqrt_expPartialSum {θ : ℝ}
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_exp_int : ∀ ϑ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (ϑ * Y 0 ω)) μ)
    (hθ : θ ∈ Set.Ioo (-δ) δ) (n : ℕ) :
    μ[fun ω ↦ Real.sqrt (expPartialSum Y μ θ n ω)] =
      Real.exp ((n : ℝ) * (cgf (Y 0) μ (θ / 2) - cgf (Y 0) μ θ / 2)) := by
  have hhalf : θ / 2 ∈ Set.Ioo (-δ) δ := by
    constructor <;> linarith [hθ.1, hθ.2]
  have hPartial :
      μ[fun ω ↦ Real.exp ((θ / 2) * partialSum Y n ω)] =
        Real.exp ((n : ℝ) * cgf (Y 0) μ (θ / 2)) := by
    exact integral_exp_partialSum hY_indep hY_ident (hY_exp_int (θ / 2) hhalf) n
  -- Rewrite `√(Z_n^θ)` as the exponential moment of the partial sum at parameter `θ / 2`.
  calc
    μ[fun ω ↦ Real.sqrt (expPartialSum Y μ θ n ω)] =
        μ[fun ω ↦ Real.exp ((θ / 2) * partialSum Y n ω - (n : ℝ) * cgf (Y 0) μ θ / 2)] := by
          congr 1
          ext ω
          change Real.sqrt (Real.exp (θ * partialSum Y n ω - (n : ℝ) * cgf (Y 0) μ θ)) =
            Real.exp ((θ / 2) * partialSum Y n ω - (n : ℝ) * cgf (Y 0) μ θ / 2)
          rw [← Real.exp_half]
          congr 1
          ring
    _ = Real.exp ((n : ℝ) * (cgf (Y 0) μ (θ / 2) - cgf (Y 0) μ θ / 2)) := by
          have hconst_factor :
              μ[fun ω ↦ Real.exp ((θ / 2) * partialSum Y n ω - (n : ℝ) * cgf (Y 0) μ θ / 2)] =
                Real.exp (-(n : ℝ) * cgf (Y 0) μ θ / 2) *
                  μ[fun ω ↦ Real.exp ((θ / 2) * partialSum Y n ω)] := by
            have hrepr :
                (fun ω ↦ Real.exp ((θ / 2) * partialSum Y n ω - (n : ℝ) * cgf (Y 0) μ θ / 2)) =
                  fun ω ↦
                    Real.exp (-(n : ℝ) * cgf (Y 0) μ θ / 2) *
                      Real.exp ((θ / 2) * partialSum Y n ω) := by
              funext ω
              rw [sub_eq_add_neg, Real.exp_add, neg_mul, neg_div, mul_comm]
            rw [hrepr, integral_const_mul]
          rw [hconst_factor,
            hPartial,
            ← Real.exp_add]
          congr 1
          ring

/-- For every nonzero parameter `θ` in the exponential-moment interval, the
expectations `E[√(Z_n^θ)]` decay to `0`. -/
theorem tendsto_integral_sqrt_expPartialSum {θ : ℝ}
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_not_ae_const : ¬ ∃ c : ℝ, Y 0 =ᵐ[μ] fun _ ↦ c)
    (hY_exp_int : ∀ ϑ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (ϑ * Y 0 ω)) μ)
    (hθ : θ ∈ Set.Ioo (-δ) δ) (hθ_ne : θ ≠ 0) :
    Filter.Tendsto
      (fun n ↦ μ[fun ω ↦ Real.sqrt (expPartialSum Y μ θ n ω)])
      Filter.atTop (nhds 0) := by
  have hgap :
      cgf (Y 0) μ (θ / 2) - cgf (Y 0) μ θ / 2 < 0 :=
    cgfHalfGap_neg (Y := Y) (μ := μ) (δ := δ) hY_not_ae_const hY_exp_int hθ hθ_ne
  have hgeom :
      Filter.Tendsto
        (fun n : ℕ ↦ Real.exp ((n : ℝ) * (cgf (Y 0) μ (θ / 2) - cgf (Y 0) μ θ / 2)))
        Filter.atTop (nhds 0) := by
    -- The strict-convexity gap is negative, so the explicit exponential term decays to `0`.
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hgap
  -- Rewrite the square-root expectation sequence into the geometric term from the exponential moment estimate.
  refine Filter.Tendsto.congr' ?_ hgeom
  exact Filter.Eventually.of_forall fun n ↦
    (integral_sqrt_expPartialSum (Y := Y) (μ := μ) (δ := δ) hY_indep hY_ident hY_exp_int
      hθ n).symm

omit [IsProbabilityMeasure μ] in
/-- Because `Z_n^θ` is nonnegative, taking square roots preserves the
threshold events used in Markov's inequality. -/
private theorem cramerLundbergSqrtThresholdEvent_iff {θ ε : ℝ} (n : ℕ) :
    {ω | Real.sqrt ε ≤ Real.sqrt (expPartialSum Y μ θ n ω)} =
      {ω | ε ≤ expPartialSum Y μ θ n ω} := by
  ext ω
  have hnonneg : 0 ≤ expPartialSum Y μ θ n ω := by
    rw [expPartialSum_apply]
    positivity
  simpa using
    (Real.sqrt_le_sqrt_iff hnonneg :
      Real.sqrt ε ≤ Real.sqrt (expPartialSum Y μ θ n ω) ↔
        ε ≤ expPartialSum Y μ θ n ω)

/-- Each fixed threshold event for `Z_n^θ` is controlled by Markov's
 inequality applied to `√(Z_n^θ)`, so the decay of the square-root moments gives a geometric upper
 bound on the event probabilities. -/
private theorem cramerLundbergThresholdProbability_le {θ ε : ℝ}
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_exp_int : ∀ ϑ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (ϑ * Y 0 ω)) μ)
    (hθ : θ ∈ Set.Ioo (-δ) δ) (hε : 0 < ε) (n : ℕ) :
    μ.real {ω | ε ≤ expPartialSum Y μ θ n ω} ≤
      (Real.sqrt ε)⁻¹ *
        Real.exp ((n : ℝ) * (cgf (Y 0) μ (θ / 2) - cgf (Y 0) μ θ / 2)) := by
  have hsqrt_nonneg :
      0 ≤ᵐ[μ] fun ω ↦ Real.sqrt (expPartialSum Y μ θ n ω) := by
    filter_upwards with ω
    positivity
  have hsqrt_int :
      Integrable (fun ω ↦ Real.sqrt (expPartialSum Y μ θ n ω)) μ := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_sqrt_expPartialSum (Y := Y) (μ := μ) (δ := δ) hY_indep hY_ident
      hY_exp_int hθ n]
    exact Real.exp_ne_zero _
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hmarkov :
      Real.sqrt ε *
          μ.real {ω | ε ≤ expPartialSum Y μ θ n ω} ≤
        μ[fun ω ↦ Real.sqrt (expPartialSum Y μ θ n ω)] := by
    have hset :
        {ω | Real.sqrt ε ≤ Real.sqrt (expPartialSum Y μ θ n ω)} =
          {ω | ε ≤ expPartialSum Y μ θ n ω} :=
      cramerLundbergSqrtThresholdEvent_iff (Y := Y) (μ := μ) (n := n) (θ := θ) (ε := ε)
    have hmarkovSqrt :
        Real.sqrt ε *
            μ.real {ω | Real.sqrt ε ≤ Real.sqrt (expPartialSum Y μ θ n ω)} ≤
          μ[fun ω ↦ Real.sqrt (expPartialSum Y μ θ n ω)] :=
      MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ) hsqrt_nonneg hsqrt_int
        (Real.sqrt ε)
    -- Replace the threshold event by its square-root form and apply Markov's inequality there.
    rw [hset] at hmarkovSqrt
    exact hmarkovSqrt
  have hdiv :
      μ.real {ω | ε ≤ expPartialSum Y μ θ n ω} ≤
        μ[fun ω ↦ Real.sqrt (expPartialSum Y μ θ n ω)] / Real.sqrt ε := by
    exact (le_div_iff₀ hsqrt_pos).2 <| by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmarkov
  -- Insert the explicit square-root expectation from the midpoint formula.
  calc
    μ.real {ω | ε ≤ expPartialSum Y μ θ n ω} ≤
        μ[fun ω ↦ Real.sqrt (expPartialSum Y μ θ n ω)] / Real.sqrt ε := hdiv
    _ =
        (Real.sqrt ε)⁻¹ *
          Real.exp ((n : ℝ) * (cgf (Y 0) μ (θ / 2) - cgf (Y 0) μ θ / 2)) := by
        rw [integral_sqrt_expPartialSum (Y := Y) (μ := μ) (δ := δ) hY_indep hY_ident
          hY_exp_int hθ n]
        simp [div_eq_mul_inv, mul_comm]

/-- The threshold events for the exponential martingale are summable
for every fixed positive threshold, because the bound from
`cramerLundbergThresholdProbability_le` is geometric in `n`. -/
private theorem cramerLundbergThresholdEventsSummable {θ ε : ℝ}
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_not_ae_const : ¬ ∃ c : ℝ, Y 0 =ᵐ[μ] fun _ ↦ c)
    (hY_exp_int : ∀ ϑ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (ϑ * Y 0 ω)) μ)
    (hθ : θ ∈ Set.Ioo (-δ) δ) (hθ_ne : θ ≠ 0) (hε : 0 < ε) :
    (∑' n : ℕ, μ {ω | ε ≤ expPartialSum Y μ θ n ω}) ≠ ⊤ := by
  let gap : ℝ := cgf (Y 0) μ (θ / 2) - cgf (Y 0) μ θ / 2
  have hgap : gap < 0 := by
    simpa [gap] using
      cgfHalfGap_neg (Y := Y) (μ := μ) (δ := δ) hY_not_ae_const hY_exp_int hθ hθ_ne
  have hgeom :
      Summable (fun n : ℕ ↦ (Real.sqrt ε)⁻¹ * Real.exp ((n : ℝ) * gap)) := by
    have hr_nonneg : 0 ≤ Real.exp gap := by positivity
    have hr_lt_one : Real.exp gap < 1 := by
      exact Real.exp_lt_one_iff.2 hgap
    have hbase : Summable (fun n : ℕ ↦ Real.exp ((n : ℝ) * gap)) := by
      simpa [Real.exp_nat_mul] using
        (summable_geometric_of_lt_one hr_nonneg hr_lt_one)
    exact hbase.mul_left ((Real.sqrt ε)⁻¹)
  have hreal :
      Summable
        (fun n : ℕ ↦ μ.real {ω | ε ≤ expPartialSum Y μ θ n ω}) := by
    -- The Markov bound is geometric because the midpoint convexity gap is negative.
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
    simpa [gap] using
      cramerLundbergThresholdProbability_le (Y := Y) (μ := μ) (δ := δ) hY_indep hY_ident
        hY_exp_int hθ hε n
  -- Convert the real-valued summability back to finiteness of the ENNReal total mass.
  simpa [ENNReal.ofReal_toReal, measure_ne_top] using hreal.tsum_ofReal_ne_top

/-- The normalized exponential partial sums of independent, identically distributed,
almost surely nonconstant increments tend to zero almost surely at every nonzero tilt
in the interval of finite exponential moments. -/
theorem expPartialSum_tendsto_zero_ae {θ : ℝ}
    (hY_indep : iIndepFun Y μ) (hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ)
    (hY_not_ae_const : ¬ ∃ c : ℝ, Y 0 =ᵐ[μ] fun _ ↦ c)
    (hY_exp_int : ∀ ϑ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (ϑ * Y 0 ω)) μ)
    (hθ : θ ∈ Set.Ioo (-δ) δ) (hθ_ne : θ ≠ 0) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n ↦ expPartialSum Y μ θ n ω) Filter.atTop (nhds 0) := by
  let threshold : ℕ → ℕ → Set Ω := fun m n ↦
    {ω | (1 / ((m : ℝ) + 1)) ≤ expPartialSum Y μ θ n ω}
  have hthreshold_ae :
      ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ n in Filter.atTop, ω ∉ threshold m n := by
    rw [ae_all_iff]
    intro m
    -- Each fixed reciprocal threshold belongs to the summable family from the exponential moment estimate.
    have hsummable :
        (∑' n : ℕ, μ (threshold m n)) ≠ ⊤ := by
      simpa [threshold] using
        cramerLundbergThresholdEventsSummable (Y := Y) (μ := μ) (δ := δ) hY_indep hY_ident
          hY_not_ae_const hY_exp_int hθ hθ_ne (by positivity : 0 < 1 / ((m : ℝ) + 1))
    simpa [threshold] using
      (MeasureTheory.ae_eventually_notMem (μ := μ) (s := threshold m) hsummable)
  filter_upwards [hthreshold_ae] with ω hω
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  rcases Filter.eventually_atTop.1 (hω m) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnot_mem : ω ∉ threshold m n := hN n hn
  have hlt :
      expPartialSum Y μ θ n ω < 1 / ((m : ℝ) + 1) := by
    by_contra hge
    exact hnot_mem (not_lt.mp hge)
  have hltε : expPartialSum Y μ θ n ω < ε := lt_trans hlt hm
  have hnonneg : 0 ≤ expPartialSum Y μ θ n ω := by
    rw [expPartialSum_apply]
    positivity
  -- The pathwise process is nonnegative, so closeness to `0` is just an upper bound.
  simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hltε

end

end ProbabilityTheory
