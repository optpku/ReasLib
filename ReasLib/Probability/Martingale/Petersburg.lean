/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.MeasureTheory.Function.LpConvergence
public import ReasLib.Probability.Distributions.FairCoin
public import ReasLib.Probability.Martingale.PartialSum
public import ReasLib.Probability.Process.StochasticIntegral
public import Mathlib.Probability.Martingale.Convergence
import ReasLib.Probability.Martingale.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Petersburg doubling strategy

A gambler doubles the stake after each loss on a fair coin and stops at the first
win. The accumulated gain is the stochastic integral of this predictable stake
against the cumulative payoff martingale. After `n` rounds, the gain is `1 - 2^n`
if every round was lost and `1` if a win has occurred.

The gain process is a martingale with expectation zero at every finite time.
It converges almost surely to one, fails to converge in mean, and is not uniformly
integrable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 9 and 11.
-/

public section

open MeasureTheory
open scoped BigOperators MeasureTheory ProbabilityTheory

namespace ProbabilityTheory.Petersburg

/-- The round payoff attached to one coin toss: `false` is the loss `-1`, `true` is the
win `1`. -/
@[expose] def roundPayoff : Bool → ℝ
  | false => -1
  | true => 1

/-- A loss pays `-1`. -/
@[simp] theorem roundPayoff_false : roundPayoff false = -1 := rfl
/-- A win pays `1`. -/
@[simp] theorem roundPayoff_true : roundPayoff true = 1 := rfl

/-- The doubling stake: before round `n + 1`, the gambler stakes `2^n` exactly when the
first `n` rounds have all been losses, and otherwise stakes `0`. -/
@[expose] def stake (n : ℕ) (ω : FairCoin.Sequence) : ℝ :=
  if ∀ k < n, ω k = false then (2 : ℝ) ^ n else 0

/-- The cumulative Petersburg gain `S_n = ∑_{k < n} H_k D_k`. -/
@[expose] def gain (n : ℕ) (ω : FairCoin.Sequence) : ℝ :=
  ∑ k ∈ Finset.range n, stake k ω * roundPayoff (ω k)

/-- After `n` rounds, the Petersburg gain is `1 - 2^n` exactly on the
all-loss prefix event and equals `1` once a win has occurred. -/
theorem gain_eq_if_allPrefixLosses (n : ℕ) (ω : FairCoin.Sequence) :
    gain n ω =
      if ∀ k < n, ω k = false then 1 - (2 : ℝ) ^ n else 1 := by
  induction n with
  | zero =>
      -- The empty sum matches the empty-prefix branch `1 - 2^0 = 0`.
      simp [gain]
  | succ n ih =>
      -- Freeze the first `n` rounds as the main branching invariant, then inspect round `n`.
      have hsplit :
          gain (n + 1) ω =
            gain n ω + stake n ω * roundPayoff (ω n) := by
        -- Separate the final summand from the earlier cumulative gain.
        rw [gain, Finset.sum_range_succ, gain]
      by_cases hprefix : ∀ k < n, ω k = false
      · have hstake : stake n ω = (2 : ℝ) ^ n := by
          rw [stake, if_pos hprefix]
        rw [hsplit, ih, if_pos hprefix]
        cases hωn : ω n with
        | false =>
            have hall : ∀ k < n + 1, ω k = false := by
              -- One more loss extends the all-loss prefix by one step.
              intro k hk
              by_cases hkn : k = n
              · simpa [hkn] using hωn
              · exact hprefix k (by omega)
            rw [if_pos hall]
            -- Another loss subtracts the current doubled stake.
            simp [hstake, pow_succ]
            ring
        | true =>
            have hnotall : ¬ ∀ k < n + 1, ω k = false := by
              -- A win at time `n` breaks the longer all-loss prefix exactly at that index.
              intro hall
              have hnfalse : ω n = false := hall n (by omega)
              simp [hωn] at hnfalse
            rw [if_neg hnotall]
            -- The first win at time `n` recovers the net profit `1`.
            simp [hstake]
      · have hstake : stake n ω = 0 := by
          rw [stake, if_neg hprefix]
        have hnotall : ¬ ∀ k < n + 1, ω k = false := by
          -- If an earlier prefix already contains a win, the longer prefix cannot be all losses.
          intro hall
          exact hprefix (fun k hk ↦ hall k (by omega))
        rw [hsplit, ih, if_neg hprefix, if_neg hnotall]
        -- After the first win, all later stakes vanish, so the partial sum stays at `1`.
        simp [hstake]

/-- The `{-1,1}`-valued Petersburg round-payoff process on the fair Bernoulli sequence space,
obtained by evaluating `roundPayoff` on each coordinate. -/
@[expose] def roundPayoffProcess : ℕ → FairCoin.Sequence → ℝ :=
  fun n ω ↦ roundPayoff (ω n)

/-- The Petersburg round-payoff process is strongly measurable at every time. -/
theorem stronglyMeasurable_roundPayoffProcess (n : ℕ) :
    StronglyMeasurable (roundPayoffProcess n) := by
  -- The payoff coordinate is the measurable finite-valued payoff map composed with evaluation.
  exact
    ((measurable_of_finite roundPayoff).comp (measurable_pi_apply n)).stronglyMeasurable

/-- The cumulative round payoff is strongly measurable at each time. -/
private theorem stronglyMeasurable_cumulativePayoff (n : ℕ) :
    StronglyMeasurable (partialSum roundPayoffProcess n) :=
  (partialSum_measurable roundPayoffProcess
    (fun n ↦ (stronglyMeasurable_roundPayoffProcess n).measurable) n).stronglyMeasurable

/-- The natural filtration generated by the cumulative Petersburg payoff process. -/
def payoffFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace FairCoin.Sequence) :=
  Filtration.natural (partialSum roundPayoffProcess) stronglyMeasurable_cumulativePayoff

/-- The Petersburg payoff coordinates are independent under the fair
Bernoulli product measure. -/
private theorem iIndepFun_roundPayoffProcess :
    iIndepFun roundPayoffProcess FairCoin.sequenceMeasure := by
  -- Compose the independent coordinate projections on the Bernoulli product space with the fixed
  -- payoff map `false ↦ -1`, `true ↦ 1`.
  have h :
      iIndepFun (fun i (ω : FairCoin.Sequence) ↦ roundPayoff (ω i))
        FairCoin.sequenceMeasure := by
    simpa [FairCoin.sequenceMeasure] using
      (ProbabilityTheory.iIndepFun_infinitePi
        (P := fun _ : ℕ ↦ (PMF.uniformOfFintype Bool).toMeasure)
        (fun _ ↦ measurable_of_finite roundPayoff))
  exact h

/-- Each Petersburg payoff coordinate is integrable. -/
private theorem integrable_roundPayoffProcess (n : ℕ) :
    Integrable (roundPayoffProcess n) FairCoin.sequenceMeasure := by
  -- Pull back the integrable two-point payoff map along the `n`th coordinate evaluation.
  exact
    ((measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ (PMF.uniformOfFintype Bool).toMeasure) n).integrable_comp_of_integrable
        (g := roundPayoff) (Integrable.of_finite))

/-- Each Petersburg payoff coordinate has expectation `0`. -/
private theorem integral_roundPayoffProcess_eq_zero (n : ℕ) :
    ∫ ω, roundPayoffProcess n ω ∂ FairCoin.sequenceMeasure = 0 := by
  have hmap :
      Measure.map (fun ω : FairCoin.Sequence ↦ ω n) FairCoin.sequenceMeasure =
        (PMF.uniformOfFintype Bool).toMeasure := by
    simpa [FairCoin.sequenceMeasure] using
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ (PMF.uniformOfFintype Bool).toMeasure) n).map_eq
  -- Push the integral forward to the one-coordinate Bernoulli law.
  calc
    ∫ ω, roundPayoffProcess n ω ∂ FairCoin.sequenceMeasure
        =
          ∫ ω, roundPayoff ((fun ω : FairCoin.Sequence ↦ ω n) ω)
            ∂ FairCoin.sequenceMeasure := by
            rfl
    _ = ∫ b : Bool, roundPayoff b ∂Measure.map (fun ω : FairCoin.Sequence ↦ ω n)
          FairCoin.sequenceMeasure := by
            symm
            exact MeasureTheory.integral_map (μ := FairCoin.sequenceMeasure)
              (φ := fun ω : FairCoin.Sequence ↦ ω n) (measurable_pi_apply n).aemeasurable
              (measurable_of_finite roundPayoff).aestronglyMeasurable
    _ = ∫ b : Bool, roundPayoff b ∂((PMF.uniformOfFintype Bool).toMeasure) := by
          rw [hmap]
    _ = 0 := by
          rw [PMF.integral_eq_sum]
          norm_num [roundPayoff, PMF.uniformOfFintype_apply]

/-- Consecutive cumulative Petersburg payoffs differ by the current
round payoff. -/
private theorem cumulativePayoff_succ_sub (n : ℕ) (ω : FairCoin.Sequence) :
    partialSum roundPayoffProcess (n + 1) ω - partialSum roundPayoffProcess n ω =
      roundPayoffProcess n ω := by
  -- The difference of successive partial sums is the singleton `Ico` block at the new time.
  simpa using partialSum_sub_eq_sum_Ico roundPayoffProcess (Nat.le_succ n) ω

/-- The shifted filtration that reveals precisely the payoff increments
available before each cumulative sum `X n`. -/
private def incrementFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace FairCoin.Sequence) where
  seq
    | 0 => ⊥
    | n + 1 =>
        Filtration.natural roundPayoffProcess
          stronglyMeasurable_roundPayoffProcess n
  mono' := by
    intro i j hij
    cases j with
    | zero =>
        have hi : i = 0 := Nat.eq_zero_of_le_zero hij
        subst hi
        exact le_rfl
    | succ j =>
        cases i with
        | zero =>
            exact bot_le
        | succ i =>
            exact (Filtration.natural roundPayoffProcess
              stronglyMeasurable_roundPayoffProcess).mono
              (Nat.succ_le_succ_iff.mp hij)
  le' := by
    intro n
    cases n with
    | zero =>
        exact bot_le
    | succ n =>
        exact (Filtration.natural roundPayoffProcess
          stronglyMeasurable_roundPayoffProcess).le n

/-- The doubling strategy `H`, with constant initial stake `H_0 = 1` and, for
time `n + 1`, the stake `stake n`. -/
@[expose] def doublingStrategy : ℕ → FairCoin.Sequence → ℝ
  | 0, _ => 1
  | n + 1, ω => stake n ω

/-- The cumulative Petersburg round-payoff process is a martingale for its natural filtration. -/
theorem cumulativePayoff_martingale :
    Martingale (partialSum roundPayoffProcess) payoffFiltration FairCoin.sequenceMeasure := by
  let X := partialSum roundPayoffProcess
  let Xshift : ℕ → FairCoin.Sequence → ℝ := fun n ω ↦ X (n + 1) ω
  let ℱinc : Filtration ℕ (inferInstance : MeasurableSpace FairCoin.Sequence) :=
    Filtration.natural roundPayoffProcess stronglyMeasurable_roundPayoffProcess
  have hShift :
      Martingale Xshift ℱinc FairCoin.sequenceMeasure := by
    simpa [Xshift, ℱinc, shiftedPartialSum] using
      martingale_shiftedPartialSum_of_mean_zero
        (Y := roundPayoffProcess)
        (μ := FairCoin.sequenceMeasure)
        (hY_meas := fun n ↦ (stronglyMeasurable_roundPayoffProcess n).measurable)
        integrable_roundPayoffProcess
        integral_roundPayoffProcess_eq_zero
        iIndepFun_roundPayoffProcess
  have hPreAdapt : StronglyAdapted incrementFiltration X := by
    intro n
    cases n with
    | zero =>
        change StronglyMeasurable[⊥] (fun _ : FairCoin.Sequence ↦ (0 : ℝ))
        exact stronglyMeasurable_const
    | succ n =>
        change StronglyMeasurable[ℱinc n] (Xshift n)
        exact hShift.stronglyAdapted n
  have hPreInt : ∀ n, Integrable (X n) FairCoin.sequenceMeasure := by
    intro n
    cases n with
    | zero =>
        change Integrable (fun _ : FairCoin.Sequence ↦ (0 : ℝ)) FairCoin.sequenceMeasure
        exact
          (integrable_const (0 : ℝ) : Integrable (fun _ : FairCoin.Sequence ↦ (0 : ℝ))
            FairCoin.sequenceMeasure)
    | succ n =>
        simpa [Xshift] using hShift.integrable n
  have hPre :
      Martingale X incrementFiltration FairCoin.sequenceMeasure := by
    refine martingale_nat hPreAdapt hPreInt ?_
    intro n
    cases n with
    | zero =>
        have hmean0 : ∫ ω, X 1 ω ∂ FairCoin.sequenceMeasure = 0 := by
          simpa [X, partialSum_apply] using integral_roundPayoffProcess_eq_zero 0
        have hbot0 :
            FairCoin.sequenceMeasure[X 1 | incrementFiltration 0] =ᵐ[FairCoin.sequenceMeasure]
              fun _ ↦ ∫ ω, X 1 ω ∂ FairCoin.sequenceMeasure := by
          -- Conditioning the first payoff on the trivial sigma-algebra returns its mean.
          change FairCoin.sequenceMeasure[X 1 | ⊥] =ᵐ[FairCoin.sequenceMeasure]
            fun _ ↦ ∫ ω, X 1 ω ∂ FairCoin.sequenceMeasure
          exact Filter.EventuallyEq.of_eq
            (MeasureTheory.condExp_bot (μ := FairCoin.sequenceMeasure) (f := X 1))
        have hconst0 :
            (fun _ : FairCoin.Sequence ↦ ∫ ω, X 1 ω ∂ FairCoin.sequenceMeasure) =
              (0 : FairCoin.Sequence → ℝ) := by
          funext ω
          exact hmean0
        have hbot :
            FairCoin.sequenceMeasure[X 1 | incrementFiltration 0] =ᵐ[FairCoin.sequenceMeasure]
              (0 : FairCoin.Sequence → ℝ) :=
          hbot0.trans (Filter.EventuallyEq.of_eq hconst0)
        change (0 : FairCoin.Sequence → ℝ) =ᵐ[FairCoin.sequenceMeasure]
          FairCoin.sequenceMeasure[X 1 | incrementFiltration 0]
        exact hbot.symm
    | succ n =>
        have hsucc :
            FairCoin.sequenceMeasure[Xshift (n + 1) | ℱinc n] =ᵐ[FairCoin.sequenceMeasure] Xshift n := by
          simpa [Xshift, ℱinc] using hShift.condExp_ae_eq (Nat.le_succ n)
        change X (n + 1) =ᵐ[FairCoin.sequenceMeasure]
          FairCoin.sequenceMeasure[X (n + 2) | incrementFiltration (n + 1)]
        simpa [incrementFiltration, ℱinc] using hsucc.symm
  have hNatLe : payoffFiltration ≤ incrementFiltration := by
    intro i
    change (⨆ j ≤ i, MeasurableSpace.comap (X j) inferInstance) ≤
      incrementFiltration i
    exact iSup₂_le fun j hj ↦
      measurable_iff_comap_le.mp (hPreAdapt.adapted.measurable_le hj)
  have hNatAdapted : Adapted payoffFiltration X := by
    simpa [payoffFiltration] using
      (Filtration.stronglyAdapted_natural
        stronglyMeasurable_cumulativePayoff).adapted
  exact martingale_of_le_filtration hNatLe hPre hNatAdapted

-- Proof sketch: the increment `X (k + 1) - X k` is exactly the round payoff
-- `roundPayoffProcess k`, while `H (k + 1)` is `stake k`; unfolding both
-- finite sums gives the gain process.
/-- The discrete stochastic integral for the Petersburg doubling strategy recovers the cumulative
gain process. -/
theorem stochasticIntegral_doublingStrategy_eq_gain (n : ℕ)
    (ω : FairCoin.Sequence) :
    stochasticIntegral doublingStrategy (partialSum roundPayoffProcess) n ω = gain n ω := by
  let X := partialSum roundPayoffProcess
  induction n with
  | zero =>
      -- Both processes start from the empty sum.
      simp [ProbabilityTheory.stochasticIntegral_apply, gain]
  | succ n ih =>
      -- Append the new stochastic-integral summand and identify it with the new game payoff.
      calc
        stochasticIntegral doublingStrategy X (n + 1) ω
            = stochasticIntegral doublingStrategy X n ω
                + doublingStrategy (n + 1) ω * (X (n + 1) ω - X n ω) := by
                  simp [ProbabilityTheory.stochasticIntegral_apply, Finset.sum_range_succ]
        _ = gain n ω
              + doublingStrategy (n + 1) ω * (X (n + 1) ω - X n ω) := by
                  rw [ih]
        _ = gain n ω
              + stake n ω * roundPayoff (ω n) := by
                  simp [X, doublingStrategy, cumulativePayoff_succ_sub,
                    roundPayoffProcess]
        _ = gain (n + 1) ω := by
                  simp [gain, Finset.sum_range_succ]

/-- The Petersburg gain process changes by the current stake times the
current cumulative-payoff increment. -/
private theorem gain_succ_sub (n : ℕ) (ω : FairCoin.Sequence) :
    gain (n + 1) ω - gain n ω =
      doublingStrategy (n + 1) ω *
        (partialSum roundPayoffProcess (n + 1) ω - partialSum roundPayoffProcess n ω) := by
  let X := partialSum roundPayoffProcess
  -- Expand the new gain summand and rewrite the cumulative-payoff increment pathwise.
  calc
    gain (n + 1) ω - gain n ω
        = stake n ω * roundPayoff (ω n) := by
            rw [gain, Finset.sum_range_succ, gain]
            ring
    _ = doublingStrategy (n + 1) ω * (X (n + 1) ω - X n ω) := by
            simp [X, doublingStrategy, cumulativePayoff_succ_sub,
              roundPayoffProcess]

/-- After `n` rounds, the cumulative payoff `X n` cannot be smaller than
`-n`. -/
private theorem neg_nat_le_cumulativePayoff (n : ℕ) (ω : FairCoin.Sequence) :
    -(n : ℝ) ≤ partialSum roundPayoffProcess n ω := by
  let X := partialSum roundPayoffProcess
  induction n with
  | zero =>
      simp [partialSum]
  | succ n ih =>
      cases hωn : ω n with
      | false =>
          have hstep : X (n + 1) ω = X n ω - 1 := by
            linarith [cumulativePayoff_succ_sub n ω,
              show roundPayoffProcess n ω = (-1 : ℝ) by
                simp [roundPayoffProcess, hωn]]
          calc
            -((n + 1 : ℕ) : ℝ) = -(n : ℝ) - 1 := by
                norm_num [Nat.cast_add, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
            _ ≤ X n ω - 1 := sub_le_sub_right ih 1
            _ = X (n + 1) ω := by rw [hstep]
      | true =>
          have hstep : X (n + 1) ω = X n ω + 1 := by
            linarith [cumulativePayoff_succ_sub n ω,
              show roundPayoffProcess n ω = (1 : ℝ) by
                simp [roundPayoffProcess, hωn]]
          calc
            -((n + 1 : ℕ) : ℝ) ≤ -(n : ℝ) + 1 := by
                norm_num [Nat.cast_add]
            _ ≤ X n ω + 1 := by
                simpa [add_comm, add_left_comm, add_assoc] using add_le_add_right ih 1
            _ = X (n + 1) ω := by rw [hstep]

/-- An initial block of `n` losses is equivalent to the cumulative
payoff after `n` rounds being `-n`. -/
private theorem allPrefixLosses_iff_cumulativePayoff_eq_negNat (n : ℕ) (ω : FairCoin.Sequence) :
    (∀ k < n, ω k = false) ↔ partialSum roundPayoffProcess n ω = -(n : ℝ) := by
  let X := partialSum roundPayoffProcess
  induction n with
  | zero =>
      -- The empty prefix is vacuously all losses, and the empty payoff sum is `0`.
      simp [partialSum]
  | succ n ih =>
      constructor
      · intro hall
        have hprefix : ∀ k < n, ω k = false := by
          intro k hk
          exact hall k (Nat.lt_trans hk (Nat.lt_succ_self n))
        have hωn : ω n = false := hall n (Nat.lt_succ_self n)
        have hXn : X n ω = -(n : ℝ) := ih.mp hprefix
        -- Append one more loss to the prefix-sum identity.
        have hstep :
            X (n + 1) ω - X n ω = -1 := by
          simpa [roundPayoffProcess, hωn] using cumulativePayoff_succ_sub n ω
        have hnext : X (n + 1) ω = -((n + 1 : ℕ) : ℝ) := by
          calc
            X (n + 1) ω = X n ω - 1 := by linarith [hstep]
            _ = -(n : ℝ) - 1 := by rw [hXn]
            _ = -((n + 1 : ℕ) : ℝ) := by
                norm_num [Nat.cast_add, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        simpa using hnext
      · intro hsum
        change X (n + 1) ω = -((n + 1 : ℕ) : ℝ) at hsum
        cases hωn : ω n with
        | false =>
            have hstep :
                X (n + 1) ω - X n ω = -1 := by
              simpa [roundPayoffProcess, hωn] using
                cumulativePayoff_succ_sub n ω
            have hXn : X n ω = -(n : ℝ) := by
              calc
                X n ω = X (n + 1) ω + 1 := by linarith [hstep]
                _ = -((n + 1 : ℕ) : ℝ) + 1 := by rw [hsum]
                _ = -(n : ℝ) := by
                    norm_num [Nat.cast_add, add_assoc, add_left_comm, add_comm]
            have hprefix : ∀ k < n, ω k = false := ih.mpr hXn
            intro k hk
            by_cases hkn : k = n
            · simpa [hkn] using hωn
            · exact hprefix k (by omega)
        | true =>
            have hstep :
                X (n + 1) ω - X n ω = 1 := by
              simpa [roundPayoffProcess, hωn] using
                cumulativePayoff_succ_sub n ω
            have hlow : -(n : ℝ) ≤ X n ω := neg_nat_le_cumulativePayoff n ω
            have : False := by
              have hXn : X n ω = -((n + 2 : ℕ) : ℝ) := by
                calc
                  X n ω = X (n + 1) ω - 1 := by linarith [hstep]
                  _ = -((n + 1 : ℕ) : ℝ) - 1 := by rw [hsum]
                  _ = -((n + 2 : ℕ) : ℝ) := by
                      norm_num [Nat.cast_add, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
              have hlt : X n ω < -(n : ℝ) := by
                rw [hXn]
                norm_num [Nat.cast_add]
              exact (not_lt_of_ge hlow hlt).elim
            exact this.elim

/-- The next doubling stake depends only on whether the current
cumulative payoff equals `-n`. -/
private theorem doublingStrategy_succ_eq_if_cumulativePayoff_eq_negNat (n : ℕ) :
    doublingStrategy (n + 1) =
      fun ω ↦ if partialSum roundPayoffProcess n ω = -(n : ℝ) then (2 : ℝ) ^ n else 0 := by
  let X := partialSum roundPayoffProcess
  funext ω
  by_cases hprefix : ∀ k < n, ω k = false
  · have hsum : X n ω = -(n : ℝ) :=
      (allPrefixLosses_iff_cumulativePayoff_eq_negNat n ω).mp hprefix
    rw [doublingStrategy, stake, if_pos hprefix, if_pos hsum]
  · have hsum : X n ω ≠ -(n : ℝ) := by
      intro hsum
      exact hprefix ((allPrefixLosses_iff_cumulativePayoff_eq_negNat n ω).mpr hsum)
    rw [doublingStrategy, stake, if_neg hprefix, if_neg hsum]

-- Proof sketch: the initial value is the constant function `1`, and for time `n + 1` the stake
-- depends only on whether the first `n` Bernoulli coordinates are all losses, hence is measurable
-- with respect to the time-`n` sigma-algebra generated by the cumulative payoff process
-- `X 0, ..., X n`.
/-- The Petersburg doubling strategy is predictable for the natural filtration of the cumulative
payoff process. -/
theorem isStronglyPredictable_doublingStrategy :
    IsStronglyPredictable payoffFiltration doublingStrategy := by
  let X := partialSum roundPayoffProcess
  -- Express the next stake as a piecewise-constant function of the cumulative payoff.
  classical
  have hXadapt : StronglyAdapted payoffFiltration X := by
    simpa [payoffFiltration] using
      (Filtration.stronglyAdapted_natural stronglyMeasurable_cumulativePayoff)
  rw [IsStronglyPredictable.iff_measurable_add_one]
  constructor
  · -- The initial stake is the constant process `1`.
    change StronglyMeasurable[payoffFiltration 0] (fun _ : FairCoin.Sequence ↦ (1 : ℝ))
    exact stronglyMeasurable_const
  · intro n
    have hlevel : MeasurableSet[payoffFiltration n] {ω | X n ω = -(n : ℝ)} := by
      change MeasurableSet[payoffFiltration n] (X n ⁻¹' ({-(n : ℝ)} : Set ℝ))
      exact (hXadapt n).measurable (measurableSet_singleton (-(n : ℝ)))
    -- The rewritten stake is piecewise constant on a measurable level set of `X n`.
    rw [doublingStrategy_succ_eq_if_cumulativePayoff_eq_negNat]
    change StronglyMeasurable[payoffFiltration n]
      ({ω | X n ω = -(n : ℝ)}.piecewise
        (fun _ : FairCoin.Sequence ↦ (2 : ℝ) ^ n) (fun _ : FairCoin.Sequence ↦ (0 : ℝ)))
    exact (measurable_const.piecewise hlevel measurable_const).stronglyMeasurable

-- Proof sketch: at each fixed time `n`, the stake is either `0`, `1`, or `2^(n - 1)` depending
-- on the initial-loss event, so one can bound `|H n|` uniformly by the corresponding power of `2`.
/-- The Petersburg doubling strategy is locally bounded in the sense required by the stochastic
integral criterion. -/
theorem isLocallyBoundedProcess_doublingStrategy :
    IsLocallyBoundedProcess doublingStrategy := by
  intro n
  cases n with
  | zero =>
      -- The initial stake is the constant `1`.
      refine ⟨1, by norm_num, ?_⟩
      intro ω
      simp [doublingStrategy]
  | succ n =>
      -- At time `n + 1`, the stake is either `0` or exactly `(2 : ℝ)^n`.
      refine ⟨(2 : ℝ) ^ n, by positivity, ?_⟩
      intro ω
      by_cases hprefix : ∀ k < n, ω k = false
      · have hpow : 0 ≤ (2 : ℝ) ^ n := by positivity
        rw [doublingStrategy, stake, if_pos hprefix]
        rw [abs_of_nonneg hpow]
      · simp [doublingStrategy, stake, hprefix]

-- Proof sketch: the cumulative payoff process `X` is a martingale, the doubling strategy `H` is
-- predictable and locally bounded, and the discrete stochastic-integral stability argument shows
-- that the gain process `S_n = ∑_{i=1}^n H_i D_i` is again a martingale.
/-- The Petersburg gain process is adapted because it coincides with the
stochastic integral of the predictable doubling strategy against the adapted cumulative payoff
process `X`. -/
private theorem stronglyAdapted_gain :
    StronglyAdapted payoffFiltration gain := by
  let X := partialSum roundPayoffProcess
  have hXadapt : StronglyAdapted payoffFiltration X :=
    cumulativePayoff_martingale.stronglyAdapted
  have hSIadapt :
      Adapted payoffFiltration (stochasticIntegral doublingStrategy X) :=
    stochasticIntegral_adapted isStronglyPredictable_doublingStrategy hXadapt.adapted
  have hEq :
      stochasticIntegral doublingStrategy X = gain := by
    funext n ω
    exact stochasticIntegral_doublingStrategy_eq_gain n ω
  simpa [hEq] using hSIadapt.stronglyAdapted

/-- Each fixed-time Petersburg gain is integrable under the fair
Bernoulli product measure. -/
private theorem integrable_gain (n : ℕ) :
    Integrable (gain n) FairCoin.sequenceMeasure := by
  have hEq : stochasticIntegral doublingStrategy (partialSum roundPayoffProcess) n = gain n :=
    funext (stochasticIntegral_doublingStrategy_eq_gain n)
  rw [← hEq]
  exact stochasticIntegral_integrable isStronglyPredictable_doublingStrategy
    isLocallyBoundedProcess_doublingStrategy cumulativePayoff_martingale.integrable n

/-- The one-step increment of the cumulative payoff martingale `X` has
zero conditional expectation with respect to the natural filtration at the previous time. -/
private theorem condExp_cumulativePayoff_sub_eq_zero (n : ℕ) :
    FairCoin.sequenceMeasure[fun ω ↦
      partialSum roundPayoffProcess (n + 1) ω - partialSum roundPayoffProcess n ω |
      payoffFiltration n] =ᵐ[FairCoin.sequenceMeasure] 0 := by
  let X := partialSum roundPayoffProcess
  have hXmart : Martingale X payoffFiltration FairCoin.sequenceMeasure :=
    cumulativePayoff_martingale
  have hself :
      FairCoin.sequenceMeasure[X n | payoffFiltration n] =ᵐ[FairCoin.sequenceMeasure] X n :=
    hXmart.condExp_ae_eq le_rfl
  calc
    FairCoin.sequenceMeasure[fun ω ↦ X (n + 1) ω - X n ω | payoffFiltration n] =ᵐ[
        FairCoin.sequenceMeasure]
      FairCoin.sequenceMeasure[X (n + 1) | payoffFiltration n] -
        FairCoin.sequenceMeasure[X n | payoffFiltration n] := by
          exact MeasureTheory.condExp_sub
            (hXmart.integrable (n + 1)) (hXmart.integrable n) (m := payoffFiltration n)
    _ =ᵐ[FairCoin.sequenceMeasure] X n - FairCoin.sequenceMeasure[X n | payoffFiltration n] := by
          exact (hXmart.condExp_ae_eq (Nat.le_succ n)).sub Filter.EventuallyEq.rfl
    _ =ᵐ[FairCoin.sequenceMeasure] 0 := by
          filter_upwards [hself] with ω hω
          simp [hω]

/-- The one-step increment of the Petersburg gain process has zero
conditional expectation with respect to the previous payoff filtration. -/
private theorem condExp_gain_sub_eq_zero (n : ℕ) :
    FairCoin.sequenceMeasure[fun ω ↦ gain (n + 1) ω - gain n ω |
      payoffFiltration n] =ᵐ[FairCoin.sequenceMeasure] 0 := by
  let ΔX : FairCoin.Sequence → ℝ := fun ω ↦
    partialSum roundPayoffProcess (n + 1) ω - partialSum roundPayoffProcess n ω
  obtain ⟨C, hC_nonneg, hC⟩ := isLocallyBoundedProcess_doublingStrategy (n + 1)
  have hHmeas :
      StronglyMeasurable[payoffFiltration n] (doublingStrategy (n + 1)) :=
    IsStronglyPredictable.measurable_add_one isStronglyPredictable_doublingStrategy n
  have hHmeas' :
      Measurable (doublingStrategy (n + 1)) :=
    hHmeas.measurable.mono (payoffFiltration.le n) (by rfl)
  have hIncrInt : Integrable ΔX FairCoin.sequenceMeasure :=
    (cumulativePayoff_martingale.integrable (n + 1)).sub
      (cumulativePayoff_martingale.integrable n)
  have hStepInt :
      Integrable (fun ω ↦ ΔX ω * doublingStrategy (n + 1) ω) FairCoin.sequenceMeasure := by
    simpa [mul_comm] using
      hIncrInt.bdd_mul (c := C) (hHmeas'.stronglyMeasurable.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)
  calc
    FairCoin.sequenceMeasure[fun ω ↦ gain (n + 1) ω - gain n ω |
        payoffFiltration n] =ᵐ[FairCoin.sequenceMeasure]
      FairCoin.sequenceMeasure[fun ω ↦ ΔX ω * doublingStrategy (n + 1) ω |
        payoffFiltration n] := by
          exact MeasureTheory.condExp_congr_ae <|
            Filter.Eventually.of_forall fun ω ↦ by
              simpa [ΔX, mul_comm] using gain_succ_sub n ω
    _ =ᵐ[FairCoin.sequenceMeasure]
        FairCoin.sequenceMeasure[ΔX | payoffFiltration n] *
          doublingStrategy (n + 1) := by
            exact MeasureTheory.condExp_mul_of_stronglyMeasurable_right hHmeas hStepInt hIncrInt
    _ =ᵐ[FairCoin.sequenceMeasure] 0 := by
          filter_upwards [condExp_cumulativePayoff_sub_eq_zero n] with ω hω
          change FairCoin.sequenceMeasure[ΔX | payoffFiltration n] ω *
              doublingStrategy (n + 1) ω = 0
          rw [hω]
          exact zero_mul (doublingStrategy (n + 1) ω)

/-- The Petersburg gain `S_n = ∑_{i=1}^n H_i D_i` from the doubling strategy is a martingale
for the natural filtration of the cumulative round-payoff process. -/
theorem gain_martingale :
    Martingale gain payoffFiltration FairCoin.sequenceMeasure := by
  -- The gain process is adapted, integrable, and has centered one-step conditional increments.
  exact martingale_of_condExp_sub_eq_zero_nat
    stronglyAdapted_gain
    integrable_gain
    condExp_gain_sub_eq_zero

/-- The complementary product `∏_{i < n} (1 - D_i)` is `2^n` exactly on
paths with `n` initial losses, and vanishes as soon as one win occurs before time `n`. -/
private theorem complementProd_eq_if_allPrefixLosses (n : ℕ) (ω : FairCoin.Sequence) :
    ∏ i ∈ Finset.range n, (1 - roundPayoffProcess i ω) =
      if ∀ k < n, ω k = false then (2 : ℝ) ^ n else 0 := by
  induction n with
  | zero =>
      -- The empty product matches the empty all-loss branch.
      simp
  | succ n ih =>
      -- Split off the new factor and branch on whether the first `n` rounds were all losses.
      rw [Finset.prod_range_succ]
      by_cases hprefix : ∀ k < n, ω k = false
      · rw [ih, if_pos hprefix]
        cases hωn : ω n with
        | false =>
            have hall : ∀ k < n + 1, ω k = false := by
              -- One more loss extends the all-loss prefix to length `n + 1`.
              intro k hk
              by_cases hkn : k = n
              · simpa [hkn] using hωn
              · exact hprefix k (by omega)
            rw [if_pos hall]
            -- The new complementary factor is `2` on a loss.
            simp [roundPayoffProcess, hωn, pow_succ]
            ring
        | true =>
            have hnotall : ¬ ∀ k < n + 1, ω k = false := by
              -- A win makes the new complementary factor vanish.
              intro hall
              have hnfalse : ω n = false := hall n (Nat.lt_succ_self n)
              simp [hωn] at hnfalse
            rw [if_neg hnotall]
            simp [roundPayoffProcess, hωn]
      · have hnotall : ¬ ∀ k < n + 1, ω k = false := by
          -- Once a previous win occurred, no longer prefix is all losses.
          intro hall
          exact hprefix (fun k hk ↦ hall k (by omega))
        rw [ih, if_neg hprefix, if_neg hnotall]
        simp

-- Proof sketch: expand the Petersburg gain pathwise along the first winning round; on each path,
-- the complement `1 - S_n` telescopes to the product of the independent factors
-- `1 - D_1, ..., 1 - D_n`.
/-- The complementary process `1 - S_n` of the Petersburg gain is the product of the factors
`1 - D_i`. -/
theorem one_sub_gain_eq_prod (n : ℕ) (ω : FairCoin.Sequence) :
    1 - gain n ω =
      ∏ i ∈ Finset.range n, (1 - roundPayoffProcess i ω) := by
  -- Normalize both sides to the same prefix-loss branching formula.
  rw [gain_eq_if_allPrefixLosses, complementProd_eq_if_allPrefixLosses]
  by_cases hprefix : ∀ k < n, ω k = false
  · rw [if_pos hprefix, if_pos hprefix]
    ring
  · rw [if_neg hprefix, if_neg hprefix]
    ring

section

open Filter
open scoped ENNReal Topology

/-- Every finite Petersburg gain has expectation `0` under the fair Bernoulli product measure. -/
theorem integral_gain_eq_zero (n : ℕ) :
    ∫ ω, gain n ω ∂ FairCoin.sequenceMeasure = 0 := by
  have hInt :
      ∫ ω in Set.univ, gain 0 ω ∂ FairCoin.sequenceMeasure =
        ∫ ω in Set.univ, gain n ω ∂ FairCoin.sequenceMeasure :=
    (gain_martingale.setIntegral_eq
      (i := 0) (j := n) (by simp) MeasurableSet.univ)
  calc
    ∫ ω, gain n ω ∂ FairCoin.sequenceMeasure =
        ∫ ω, gain 0 ω ∂ FairCoin.sequenceMeasure := by simpa using hInt.symm
    _ = 0 := by simp [gain]

/-- The event that the first `n` rounds are all losses. -/
private def prefixLosses (n : ℕ) : Set FairCoin.Sequence :=
  {ω | ∀ k < n, ω k = false}

/-- The prefix-loss events shrink as the prefix length grows. -/
private theorem prefixLosses_antitone :
    Antitone prefixLosses := by
  -- Forgetting the final loss condition leaves an earlier prefix-loss event.
  intro m n hmn ω hω k hk
  exact hω k (lt_of_lt_of_le hk hmn)

/-- The prefix-loss events are measurable finite-coordinate cylinders. -/
private theorem measurableSet_prefixLosses (n : ℕ) :
    MeasurableSet (prefixLosses n) := by
  -- Rewrite the event as a finite intersection of coordinate singleton events.
  have hset :
      prefixLosses n =
        ⋂ k ∈ Finset.range n, Function.eval k ⁻¹' ({false} : Set Bool) := by
    ext ω
    simp [prefixLosses]
  rw [hset]
  exact (Finset.range n).measurableSet_biInter fun k _ ↦
    (measurable_pi_apply k) (measurableSet_singleton false)

/-- The fair Bernoulli mass of `n` initial losses is `(1/2)^n`. -/
private theorem measure_prefixLosses (n : ℕ) :
    FairCoin.sequenceMeasure (prefixLosses n) = (1 / 2 : ENNReal) ^ n := by
  -- Identify the prefix-loss event with the corresponding finite product cylinder.
  have hset :
      prefixLosses n =
        Set.pi (Finset.range n) (fun _ : ℕ ↦ ({false} : Set Bool)) := by
    ext ω
    simp [prefixLosses, Set.mem_pi]
  rw [hset]
  let ν : ℕ → Measure Bool := fun _ ↦ (PMF.uniformOfFintype Bool).toMeasure
  have hpi :
      Measure.infinitePi ν
        (Set.pi (Finset.range n) (fun _ : ℕ ↦ ({false} : Set Bool))) =
          ∏ i ∈ Finset.range n, ν i ({false} : Set Bool) := by
    exact Measure.infinitePi_pi ν
      (s := Finset.range n)
      (t := fun _ : ℕ ↦ ({false} : Set Bool))
      (fun _ _ ↦ measurableSet_singleton false)
  simpa [FairCoin.sequenceMeasure, ν, PMF.uniformOfFintype_apply] using hpi

/-- Belonging to every prefix-loss event means that every toss is a
loss. -/
private theorem mem_iInter_prefixLosses_iff {ω : FairCoin.Sequence} :
    ω ∈ ⋂ n, prefixLosses n ↔ ∀ n, ω n = false := by
  constructor
  · intro hω n
    -- Read the `n`th coordinate from the `(n + 1)`-prefix all-loss event.
    have hprefix : ω ∈ prefixLosses (n + 1) := Set.mem_iInter.mp hω (n + 1)
    exact hprefix n (by omega)
  · intro hω
    -- Repackage the pointwise all-loss statement into every finite prefix event.
    refine Set.mem_iInter.mpr ?_
    intro n
    show ω ∈ prefixLosses n
    intro k hk
    exact hω k

/-- The all-loss branch has probability zero under the fair Bernoulli
product measure. -/
private theorem measure_all_losses_eq_zero :
    FairCoin.sequenceMeasure {ω : FairCoin.Sequence | ∀ n, ω n = false} = 0 := by
  have hfinite : ∃ n, FairCoin.sequenceMeasure (prefixLosses n) ≠ ⊤ := by
    -- The stage `n = 0` event is the whole space and has finite mass.
    refine ⟨0, ?_⟩
    rw [measure_prefixLosses]
    norm_num
  have hpow :
      Tendsto (fun n : ℕ ↦ (1 / 2 : NNReal) ^ n) atTop (nhds (0 : NNReal)) := by
    -- The fair-coin prefix-loss masses decay geometrically to zero.
    simpa using
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : NNReal)) (by norm_num))
  have hprefix_tendsto :
      Tendsto (fun n : ℕ ↦ FairCoin.sequenceMeasure (prefixLosses n)) atTop
        (nhds (0 : ENNReal)) := by
    have hpow_enn :
        Tendsto (fun n : ℕ ↦ ((1 / 2 : NNReal) ^ n : ENNReal)) atTop (nhds (0 : ENNReal)) := by
      exact (ENNReal.continuous_coe.tendsto 0).comp hpow
    simpa [measure_prefixLosses] using hpow_enn
  have hinter_tendsto_comp :
      Tendsto (FairCoin.sequenceMeasure ∘ prefixLosses) atTop
        (nhds (FairCoin.sequenceMeasure (⋂ n, prefixLosses n))) := by
    exact tendsto_measure_iInter_atTop
      (fun n ↦ (measurableSet_prefixLosses n).nullMeasurableSet)
      prefixLosses_antitone
      hfinite
  have hinter_tendsto :
      Tendsto (fun n : ℕ ↦ FairCoin.sequenceMeasure (prefixLosses n)) atTop
        (nhds (FairCoin.sequenceMeasure (⋂ n, prefixLosses n))) := by
    exact hinter_tendsto_comp
  have hinter : FairCoin.sequenceMeasure (⋂ n, prefixLosses n) = 0 :=
    tendsto_nhds_unique hinter_tendsto hprefix_tendsto
  -- Rewrite the exceptional all-loss branch as the decreasing intersection of prefix-loss events.
  have hset :
      {ω : FairCoin.Sequence | ∀ n, ω n = false} = ⋂ n, prefixLosses n := by
    ext ω
    rw [Set.mem_setOf_eq, mem_iInter_prefixLosses_iff]
  rw [hset]
  exact hinter

/-- Every finite Petersburg gain is pathwise bounded above by `1`, hence also almost surely. -/
theorem gain_le_one (n : ℕ) (ω : FairCoin.Sequence) :
    gain n ω ≤ 1 := by
  -- On the all-loss event the gain is `1 - 2^n`; otherwise it is `1`.
  rw [gain_eq_if_allPrefixLosses]
  by_cases hprefix : ∀ k < n, ω k = false
  · rw [if_pos hprefix]
    have hpow : 0 ≤ (2 : ℝ) ^ n := by positivity
    linarith
  · rw [if_neg hprefix]

/-- The Petersburg gain converges almost surely to the constant `1` under the fair Bernoulli
product measure. After the first win, all subsequent gains equal `1`. -/
theorem gain_ae_tendsto_one :
    ∀ᵐ ω ∂ FairCoin.sequenceMeasure, Tendsto (fun n ↦ gain n ω) atTop (nhds 1) := by
  -- Almost every path has a win, after which the gain stays constant.
  have h_not_all_losses : ∀ᵐ ω ∂ FairCoin.sequenceMeasure, ¬ ∀ n, ω n = false := by
    rw [ae_iff]
    simpa [not_not] using measure_all_losses_eq_zero
  filter_upwards [h_not_all_losses] with ω hω
  have hwin : ∃ m, ω m = true := by
    by_contra hwin
    apply hω
    intro n
    cases hωn : ω n with
    | false =>
        simp
    | true =>
        exfalso
        exact hwin ⟨n, hωn⟩
  rcases hwin with ⟨m, hm⟩
  have h_eventually : (fun _ : ℕ ↦ (1 : ℝ)) =ᶠ[atTop] fun n ↦ gain n ω := by
    refine Filter.eventually_atTop.2 ⟨m + 1, ?_⟩
    intro n hn
    have hm_lt_n : m < n := lt_of_lt_of_le (Nat.lt_succ_self m) hn
    have hnotprefix : ¬ ∀ k < n, ω k = false := by
      intro hprefix
      have hmfalse : ω m = false := hprefix m hm_lt_n
      simp [hm] at hmfalse
    change (1 : ℝ) = gain n ω
    rw [gain_eq_if_allPrefixLosses, if_neg hnotprefix]
  exact Tendsto.congr' h_eventually tendsto_const_nhds

/-- The limit process of the Petersburg gain for its payoff filtration equals `1` almost surely. -/
theorem gain_limitProcess_ae_eq_one :
    payoffFiltration.limitProcess gain FairCoin.sequenceMeasure
      =ᵐ[FairCoin.sequenceMeasure] fun _ ↦ (1 : ℝ) := by
  classical
  let hlimit :
      ∃ g : FairCoin.Sequence → ℝ,
        StronglyMeasurable[⨆ n, payoffFiltration n] g ∧
          ∀ᵐ ω ∂ FairCoin.sequenceMeasure, Tendsto (fun n ↦ gain n ω) atTop (nhds (g ω)) :=
    ⟨fun _ ↦ (1 : ℝ), stronglyMeasurable_const, gain_ae_tendsto_one⟩
  -- Unfold the owner choice: `limitProcess` selects one almost-sure limit once such a limit exists.
  rw [Filtration.limitProcess, dif_pos hlimit]
  have hchosen :
      ∀ᵐ ω ∂ FairCoin.sequenceMeasure,
        Tendsto (fun n ↦ gain n ω) atTop (nhds (Classical.choose hlimit ω)) :=
    (Classical.choose_spec hlimit).2
  -- Compare the chosen limit with the explicit a.s. limit `1`; real limits are pointwise unique.
  filter_upwards [hchosen, gain_ae_tendsto_one] with ω hω hω'
  exact tendsto_nhds_unique hω hω'

/-- The Petersburg gain fails to converge in `L¹` to its almost-sure limit `1`. Each gain has
expectation `0`, so its mean absolute error from `1` is at least `1`. -/
theorem gain_not_tendstoInMean_to_one :
    ¬ TendstoInMean FairCoin.sequenceMeasure gain (fun _ ↦ (1 : ℝ)) := by
  intro h_mean
  have hIntSub : ∀ n, Integrable (fun ω ↦ gain n ω - 1) FairCoin.sequenceMeasure := by
    intro n
    exact (gain_martingale.integrable n).sub (integrable_const 1)
  have hEq :
      (fun n ↦ eLpNorm (gain n - fun _ ↦ (1 : ℝ)) 1 FairCoin.sequenceMeasure) =
        fun n ↦ ENNReal.ofReal (∫ ω, ‖gain n ω - 1‖ ∂ FairCoin.sequenceMeasure) := by
    funext n
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp_rw [Pi.sub_apply]
    exact (ofReal_integral_norm_eq_lintegral_enorm (hIntSub n)).symm
  have hL1_ofReal :
      Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, ‖gain n ω - 1‖ ∂ FairCoin.sequenceMeasure))
        atTop (nhds 0) := by
    -- Rewrite the `L¹` seminorms as ordinary integrals of the absolute errors.
    simpa [hEq] using h_mean.tendsto_eLpNorm
  have hL1_toReal :
      Tendsto (fun n ↦ (ENNReal.ofReal (∫ ω, ‖gain n ω - 1‖ ∂ FairCoin.sequenceMeasure)).toReal)
        atTop (nhds 0) := by
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1_ofReal
    rw [ENNReal.toReal_zero] at hcomp
    exact hcomp
  have hL1 :
      Tendsto (fun n ↦ ∫ ω, ‖gain n ω - 1‖ ∂ FairCoin.sequenceMeasure) atTop (nhds 0) := by
    have hToRealEq :
        (fun n ↦ (ENNReal.ofReal (∫ ω, ‖gain n ω - 1‖ ∂ FairCoin.sequenceMeasure)).toReal) =
          fun n ↦ ∫ ω, ‖gain n ω - 1‖ ∂ FairCoin.sequenceMeasure := by
      funext n
      rw [ENNReal.toReal_ofReal]
      exact integral_nonneg fun _ ↦ norm_nonneg _
    exact Tendsto.congr' (EventuallyEq.of_eq hToRealEq) hL1_toReal
  have hLower : ∀ n, 1 ≤ ∫ ω, ‖gain n ω - 1‖ ∂ FairCoin.sequenceMeasure := by
    intro n
    have hIntegral :
        ‖∫ ω, (gain n ω - 1) ∂ FairCoin.sequenceMeasure‖ = (1 : ℝ) := by
      rw [integral_sub (gain_martingale.integrable n) (integrable_const 1)]
      simp [integral_gain_eq_zero n]
    calc
      1 = ‖∫ ω, (gain n ω - 1) ∂ FairCoin.sequenceMeasure‖ := hIntegral.symm
      _ ≤ ∫ ω, ‖gain n ω - 1‖ ∂ FairCoin.sequenceMeasure := by
        simpa using norm_integral_le_integral_norm (fun ω ↦ gain n ω - 1)
  -- The limit `0` would force the nonnegative error integrals eventually below `1 / 2`.
  have hEventually :
      ∀ᶠ n in atTop, ∫ ω, ‖gain n ω - 1‖ ∂ FairCoin.sequenceMeasure < 1 / 2 :=
    hL1.eventually <| Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hEventually
  have hAbsurd : ¬ ((1 : ℝ) ≤ 1 / 2) := by
    norm_num
  exact hAbsurd <| le_trans (hLower N) (le_of_lt (hN N le_rfl))

/-- The Petersburg gain is not uniformly integrable at exponent `1` under the fair Bernoulli
product measure. -/
theorem gain_not_uniformIntegrable :
    ¬ UniformIntegrable gain 1 FairCoin.sequenceMeasure := by
  intro hUI
  let limit := payoffFiltration.limitProcess gain FairCoin.sequenceMeasure
  have h_tendsto_limit :
      Tendsto (fun n ↦ eLpNorm (gain n - limit) 1 FairCoin.sequenceMeasure) atTop (nhds 0) :=
    gain_martingale.submartingale.tendsto_eLpNorm_one_limitProcess hUI
  have h_tendsto_one :
      Tendsto (fun n ↦ eLpNorm (gain n - fun _ ↦ (1 : ℝ)) 1 FairCoin.sequenceMeasure) atTop (nhds 0) := by
    -- Rewrite the canonical owner limit to the explicit constant limit from the previous theorem.
    have hEq :
        (fun n ↦ eLpNorm (gain n - limit) 1 FairCoin.sequenceMeasure) =
          fun n ↦ eLpNorm (gain n - fun _ ↦ (1 : ℝ)) 1 FairCoin.sequenceMeasure := by
      funext n
      exact eLpNorm_congr_ae (EventuallyEq.sub EventuallyEq.rfl
        gain_limitProcess_ae_eq_one)
    simpa [hEq] using h_tendsto_limit
  have h_mean : TendstoInMean FairCoin.sequenceMeasure gain (fun _ ↦ (1 : ℝ)) := by
    refine (tendstoInMean_iff).2 ?_
    exact ⟨fun n ↦ gain_martingale.integrable n, integrable_const 1,
      h_tendsto_one⟩
  exact gain_not_tendstoInMean_to_one h_mean

end

end ProbabilityTheory.Petersburg
