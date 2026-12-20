/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.Process.Markov.Realization
public import ReasLib.Probability.TransitionMatrix
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

public import ReasLib.Probability.Process.EntranceTime
public import Mathlib.Probability.Kernel.Irreducible

import ReasLib.Probability.Process.Markov.Restart
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Positivity

/-!
# Nearest-neighbor walks in a fixed environment

An environment assigns each integer a right-jump probability. The left jump
has the complementary probability, giving a stochastic matrix and a Markov
kernel. In an elliptic environment both jumps have positive probability at
every site, so the kernel is irreducible and each site has positive hitting
probability from any starting point.

The module also defines the local left-to-right probability ratio and the
two Solomon series built from products of these ratios and their reciprocals.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section

universe u

namespace ProbabilityTheory

/-- A one-dimensional nearest-neighbor environment on `ℤ`, assigning to each site the
probability of a jump to the right. The left-jump probability is then `1 - W.rightJumpProb x`. -/
structure RandomEnvironment where
  /-- The probability of a jump from `x` to `x + 1`. -/
  rightJumpProb : ℤ → ℝ≥0
  /-- The right-jump probabilities are at most `1`. -/
  rightJumpProb_le_one : ∀ x : ℤ, rightJumpProb x ≤ 1

/-- The one-step transition matrix on `ℤ` determined by the environment `W`: from `x` the walk
jumps to `x + 1` with probability `W.rightJumpProb x` and to `x - 1` with the complementary
probability. Its associated kernel is given by `discreteMatrixKernel`. -/
@[expose] def randomEnvironmentTransitionMatrix (W : RandomEnvironment) : ℤ → ℤ → ℝ≥0∞ :=
  fun x y ↦
    if y = x + 1 then W.rightJumpProb x
    else if y = x - 1 then (1 : ℝ≥0) - W.rightJumpProb x
    else 0

/-- Evaluating the RWRE transition matrix recovers the nearest-neighbor step
probabilities. -/
theorem randomEnvironmentTransitionMatrix_apply (W : RandomEnvironment) (x y : ℤ) :
    randomEnvironmentTransitionMatrix W x y =
      if y = x + 1 then (W.rightJumpProb x : ℝ≥0∞)
      else if y = x - 1 then (((1 : ℝ≥0) - W.rightJumpProb x : ℝ≥0) : ℝ≥0∞)
      else 0 := rfl

-- Proof sketch: every row is supported on the two neighbors `x ± 1`, and those two masses add to
-- `1`.
/-- The RWRE transition matrix is stochastic. -/
theorem randomEnvironmentTransitionMatrix_isStochastic (W : RandomEnvironment) :
    IsStochasticMatrix (randomEnvironmentTransitionMatrix W) := by
  intro x
  classical
  have hsupport :
      ∀ y ∉ ({x + 1, x - 1} : Finset ℤ), randomEnvironmentTransitionMatrix W x y = 0 := by
    intro y hy
    have hy_right : y ≠ x + 1 := by
      intro h
      exact hy (by simp [h])
    have hy_left : y ≠ x - 1 := by
      intro h
      exact hy (by simp [h])
    simp [randomEnvironmentTransitionMatrix, hy_right, hy_left]
  rw [tsum_eq_sum hsupport]
  have hneq : x + 1 ≠ x - 1 := by omega
  have hneq' : x - 1 ≠ x + 1 := by omega
  have hsum : W.rightJumpProb x + (1 - W.rightJumpProb x) = (1 : ℝ≥0) :=
    add_tsub_cancel_of_le (W.rightJumpProb_le_one x)
  have hsum_coe := congrArg (fun p : ℝ≥0 ↦ (p : ℝ≥0∞)) hsum
  simpa [randomEnvironmentTransitionMatrix, hneq, hneq'] using hsum_coe

/-- The discrete kernel associated to `randomEnvironmentTransitionMatrix W` is Markov. -/
theorem randomEnvironmentTransitionKernel_isMarkov (W : RandomEnvironment) :
    IsMarkovKernel (discreteMatrixKernel (randomEnvironmentTransitionMatrix W)) :=
  discreteMatrixKernel_isMarkovKernel _ (randomEnvironmentTransitionMatrix_isStochastic W)

/-- At the right neighbor `x + 1`, the RWRE transition matrix has mass `W.rightJumpProb x`. -/
theorem randomEnvironmentTransitionMatrix_right (W : RandomEnvironment) (x : ℤ) :
    randomEnvironmentTransitionMatrix W x (x + 1) = W.rightJumpProb x := by
  simp [randomEnvironmentTransitionMatrix]

/-- At the left neighbor `x - 1`, the RWRE transition matrix has mass `1 - W.rightJumpProb x`. -/
theorem randomEnvironmentTransitionMatrix_left (W : RandomEnvironment) (x : ℤ) :
    randomEnvironmentTransitionMatrix W x (x - 1) = (1 : ℝ≥0) - W.rightJumpProb x := by
  have hneq : x - 1 ≠ x + 1 := by omega
  simp [randomEnvironmentTransitionMatrix, hneq]

namespace RandomEnvironment

/-- A one-dimensional environment is elliptic if every right-jump probability lies strictly
between `0` and `1`. -/
@[expose] def IsElliptic (W : RandomEnvironment) : Prop :=
  ∀ x : ℤ, 0 < W.rightJumpProb x ∧ W.rightJumpProb x < 1

/-- In an elliptic environment, the right-jump probability at each site lies in `(0, 1)`. -/
theorem IsElliptic.pos_lt_one {W : RandomEnvironment} (hW : W.IsElliptic) (x : ℤ) :
    0 < W.rightJumpProb x ∧ W.rightJumpProb x < 1 :=
  hW x

/-- In an elliptic environment, every right-jump probability is positive. -/
theorem IsElliptic.pos {W : RandomEnvironment} (hW : W.IsElliptic) (x : ℤ) :
    0 < W.rightJumpProb x :=
  (hW.pos_lt_one x).1

/-- In an elliptic environment, every right-jump probability is strictly less than `1`. -/
theorem IsElliptic.lt_one {W : RandomEnvironment} (hW : W.IsElliptic) (x : ℤ) :
    W.rightJumpProb x < 1 :=
  (hW.pos_lt_one x).2

end RandomEnvironment

variable {Ω : Type u} [MeasurableSpace Ω]

/-- A process `X` with laws `P` is a random walk in the random environment `W` when it is the
discrete-time Markov-process realization with one-step transition matrix
`randomEnvironmentTransitionMatrix W`, equivalently with one-step kernel
`discreteMatrixKernel (randomEnvironmentTransitionMatrix W)`. -/
abbrev IsRandomWalkInRandomEnvironment
    (W : RandomEnvironment) (P : ℤ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℤ) : Prop :=
  IsMarkovProcessRealization
    (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n)
    P X

section EnvironmentSeries

variable {W : RandomEnvironment}

/-- The local Solomon ratio `ρ(x) = q(x) / p(x)` of the environment `W`, where
`p(x) = W.rightJumpProb x` and `q(x) = 1 - p(x)`. -/
@[expose] def randomEnvironmentRatio (W : RandomEnvironment) (x : ℤ) : ℝ≥0∞ :=
  ((1 : ℝ≥0∞) - W.rightJumpProb x) / W.rightJumpProb x

scoped[ProbabilityTheory] notation "ρ[" W "](" x ")" => randomEnvironmentRatio W x

/-- The `n`-th rightward multiplicative term in Solomon's series `R_w^+`, namely
`∏_{k=0}^n ρ(k)`. -/
@[expose] def randomEnvironmentRightSeriesTerm (W : RandomEnvironment) (n : ℕ) : ℝ≥0∞ :=
  Finset.prod (Finset.range (n + 1)) fun k ↦ ρ[W](k)

/-- The `n`-th leftward multiplicative term in Solomon's series `R_w^-`, namely
`∏_{k=-n}^{-1} ρ(k)⁻¹`, with the convention that the empty product for `n = 0` is `1`. -/
@[expose] def randomEnvironmentLeftSeriesTerm (W : RandomEnvironment) (n : ℕ) : ℝ≥0∞ :=
  Finset.prod (Finset.range n) fun k ↦ (ρ[W](-((k : ℤ) + 1)))⁻¹

/-- The right-hand Solomon series `R_w^+ = ∑_{n ≥ 0} ∏_{k=0}^n ρ(k)`. -/
@[expose] def randomEnvironmentRightSeries (W : RandomEnvironment) : ℝ≥0∞ :=
  ∑' n : ℕ, randomEnvironmentRightSeriesTerm W n

scoped[ProbabilityTheory] notation "R⁺[" W "]" => randomEnvironmentRightSeries W

/-- The left-hand Solomon series
`R_w^- = ∑_{n ≥ 0} ∏_{k=-n}^{-1} ρ(k)⁻¹`, where the `n = 0` term is the empty product `1`. -/
@[expose] def randomEnvironmentLeftSeries (W : RandomEnvironment) : ℝ≥0∞ :=
  ∑' n : ℕ, randomEnvironmentLeftSeriesTerm W n

scoped[ProbabilityTheory] notation "R⁻[" W "]" => randomEnvironmentLeftSeries W

/-- Expanding `R_w^+` gives the series `∑_{n ≥ 0} ∏_{k=0}^n ρ(k)`. -/
@[simp]
theorem randomEnvironmentRightSeries_def (W : RandomEnvironment) :
    R⁺[W] = ∑' n : ℕ, randomEnvironmentRightSeriesTerm W n := rfl

/-- Expanding `R_w^-` gives the series
`∑_{n ≥ 0} ∏_{k=-n}^{-1} ρ(k)⁻¹`, with empty `n = 0` term equal to `1`. -/
@[simp]
theorem randomEnvironmentLeftSeries_def (W : RandomEnvironment) :
    R⁻[W] = ∑' n : ℕ, randomEnvironmentLeftSeriesTerm W n := rfl

/-- The rightward Solomon product gains the new factor `ρ[W](n + 1)`
when the truncation is extended by one step. -/
theorem randomEnvironmentRightSeriesTerm_succ (W : RandomEnvironment) (n : ℕ) :
    randomEnvironmentRightSeriesTerm W (n + 1) =
      randomEnvironmentRightSeriesTerm W n * ρ[W](n + 1) := by
  -- Peel off the last factor in the finite product.
  simpa [randomEnvironmentRightSeriesTerm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    (Finset.prod_range_succ (fun k : ℕ ↦ ρ[W](k)) (n + 1))

/-- The leftward Solomon product gains the new inverse factor
`(ρ[W](-((n : ℤ) + 1)))⁻¹` when the truncation is extended by one step. -/
theorem randomEnvironmentLeftSeriesTerm_succ (W : RandomEnvironment) (n : ℕ) :
    randomEnvironmentLeftSeriesTerm W (n + 1) =
      randomEnvironmentLeftSeriesTerm W n * (ρ[W](-((n : ℤ) + 1)))⁻¹ := by
  -- Peel off the newest negative-index factor in the finite product.
  simpa [randomEnvironmentLeftSeriesTerm] using
    (Finset.prod_range_succ (fun k : ℕ ↦ (ρ[W](-((k : ℤ) + 1)))⁻¹) n)

/-- Ellipticity makes every local Solomon ratio strictly positive. -/
theorem randomEnvironmentRatio_pos (hW : W.IsElliptic) (x : ℤ) :
    0 < ρ[W](x) := by
  -- Both the numerator and denominator in `ρ(x) = q(x) / p(x)` are strictly positive.
  have hnum : 0 < ((1 : ℝ≥0∞) - W.rightJumpProb x) := by
    exact_mod_cast (tsub_pos_iff_lt.2 (hW.lt_one x))
  exact (ENNReal.div_pos_iff).2 ⟨hnum.ne', by simp⟩

/-- Ellipticity keeps each local Solomon ratio finite. -/
theorem randomEnvironmentRatio_ne_top (hW : W.IsElliptic) (x : ℤ) :
    ρ[W](x) ≠ ∞ := by
  -- The numerator is finite and the denominator is strictly positive.
  have hnum : ((1 : ℝ≥0∞) - W.rightJumpProb x) ≠ ∞ := by
    exact ENNReal.sub_ne_top (by simp)
  exact ENNReal.div_ne_top hnum (by exact_mod_cast (hW.pos x).ne')

/-- Every rightward Solomon prefix product is strictly positive in an
elliptic environment. -/
theorem randomEnvironmentRightSeriesTerm_pos (hW : W.IsElliptic) (n : ℕ) :
    0 < randomEnvironmentRightSeriesTerm W n := by
  induction n with
  | zero =>
      -- Proof comment: the zeroth prefix product is just the positive ratio `ρ[W](0)`.
      simpa [randomEnvironmentRightSeriesTerm] using randomEnvironmentRatio_pos hW (0 : ℤ)
  | succ n ih =>
      -- Proof comment: extend the prefix product by one new positive factor.
      rw [randomEnvironmentRightSeriesTerm_succ]
      exact ENNReal.mul_pos (ne_of_gt ih) (ne_of_gt (randomEnvironmentRatio_pos hW (n + 1)))

/-- Every rightward Solomon prefix product is finite in an elliptic
environment. -/
theorem randomEnvironmentRightSeriesTerm_ne_top (hW : W.IsElliptic) (n : ℕ) :
    randomEnvironmentRightSeriesTerm W n ≠ ∞ := by
  induction n with
  | zero =>
      -- Proof comment: the zeroth prefix product is the finite ratio `ρ[W](0)`.
      simpa [randomEnvironmentRightSeriesTerm] using randomEnvironmentRatio_ne_top hW (0 : ℤ)
  | succ n ih =>
      -- Proof comment: multiplying two finite ENNReal factors stays finite.
      rw [randomEnvironmentRightSeriesTerm_succ]
      exact ENNReal.mul_ne_top ih (randomEnvironmentRatio_ne_top hW (n + 1))

/-- Every leftward Solomon prefix product is strictly positive in an
elliptic environment. -/
theorem randomEnvironmentLeftSeriesTerm_pos (hW : W.IsElliptic) (n : ℕ) :
    0 < randomEnvironmentLeftSeriesTerm W n := by
  induction n with
  | zero =>
      -- Proof comment: the empty leftward product is `1`.
      simp [randomEnvironmentLeftSeriesTerm]
  | succ n ih =>
      -- Proof comment: extend the prefix by one inverse ratio, which is positive because the
      -- ratio is finite.
      rw [randomEnvironmentLeftSeriesTerm_succ]
      exact ENNReal.mul_pos (ne_of_gt ih)
        (ne_of_gt ((ENNReal.inv_pos).2 (randomEnvironmentRatio_ne_top hW (-((n : ℤ) + 1)))))

/-- Every leftward Solomon prefix product is finite in an elliptic
environment. -/
theorem randomEnvironmentLeftSeriesTerm_ne_top (hW : W.IsElliptic) (n : ℕ) :
    randomEnvironmentLeftSeriesTerm W n ≠ ∞ := by
  induction n with
  | zero =>
      -- Proof comment: the empty leftward product is finite.
      simp [randomEnvironmentLeftSeriesTerm]
  | succ n ih =>
      -- Proof comment: the extra inverse ratio is finite because the ratio is nonzero.
      rw [randomEnvironmentLeftSeriesTerm_succ]
      exact ENNReal.mul_ne_top ih
        ((ENNReal.inv_ne_top).2 (ne_of_gt (randomEnvironmentRatio_pos hW (-((n : ℤ) + 1)))))

/-- Multiplying the local Solomon ratio by the right-jump probability
recovers the left-jump probability `1 - W.rightJumpProb x`. -/
theorem randomEnvironmentRatio_mul_rightJumpProb
    (hW : W.IsElliptic) (x : ℤ) :
    ρ[W](x) * W.rightJumpProb x = (1 : ℝ≥0∞) - W.rightJumpProb x := by
  -- Cancel the positive denominator in the definition of `ρ(x)`.
  rw [randomEnvironmentRatio]
  exact ENNReal.div_mul_cancel (by exact_mod_cast (hW.pos x).ne') (by simp)

/-- Composing a positive first-step singleton mass with a positive
`n`-step singleton mass yields a positive `(n + 1)`-step singleton mass. -/
private theorem rwreKernel_singleton_pos_succ {x y z : ℤ} {n : ℕ}
    (hxy : 0 <
      ((discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) x) ({y} : Set ℤ))
    (hyz : 0 <
      (discreteMatrixKernel (randomEnvironmentTransitionMatrix W)) y ({z} : Set ℤ)) :
    0 <
      ((discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ (n + 1)) x) ({z} : Set ℤ) := by
  let κ := discreteMatrixKernel (randomEnvironmentTransitionMatrix W)
  have hmeas : Measurable fun w : ℤ ↦ κ w ({z} : Set ℤ) :=
    Kernel.measurable_coe κ (MeasurableSet.singleton z)
  have hySupport : y ∈ Function.support fun w : ℤ ↦ κ w ({z} : Set ℤ) := by
    change (κ y) ({z} : Set ℤ) ≠ 0
    exact ne_of_gt hyz
  have hsupportPos :
      0 < ((κ ^ n) x) (Function.support fun w : ℤ ↦ κ w ({z} : Set ℤ)) :=
    measure_pos_of_superset (Set.singleton_subset_iff.mpr hySupport) hxy.ne'
  -- Proof comment: the composition integral is positive because the support of the `n`-step
  -- mass contains the intermediate state `y` with positive first-step mass.
  rw [Kernel.pow_succ_apply_eq_lintegral κ n x (measurableSet_singleton z)]
  rw [MeasureTheory.lintegral_pos_iff_support hmeas]
  exact hsupportPos

/-- Following `n` successive right jumps from `x` has strictly positive
`n`-step mass in an elliptic random environment. -/
theorem randomEnvironmentRightPathMass_pos
    (hW : W.IsElliptic) (x : ℤ) :
    ∀ n : ℕ,
      0 <
        ((discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) x)
          ({x + n} : Set ℤ) := by
  intro n
  induction n generalizing x with
  | zero =>
      -- Proof comment: the zero-step kernel is the identity, so it charges the starting point
      -- with mass `1`.
      rw [pow_zero]
      simpa using!
        (show 0 < (Kernel.id x) ({x} : Set ℤ) by
          rw [Kernel.id_apply]
          simp)
  | succ n ih =>
      have hrest :
          0 <
            ((discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) x)
              ({x + n} : Set ℤ) := ih x
      have hlast :
          0 < (discreteMatrixKernel (randomEnvironmentTransitionMatrix W)) (x + n)
              ({x + (n + 1)} : Set ℤ) := by
            have hendpoint : x + ((n : ℤ) + 1) = (x + n) + 1 := by omega
            rw [discreteMatrixKernel_apply_singleton, hendpoint, randomEnvironmentTransitionMatrix_right]
            exact_mod_cast hW.pos (x + n)
      exact rwreKernel_singleton_pos_succ hrest hlast

/-- Following `n` successive left jumps from `x` has strictly positive
`n`-step mass in an elliptic random environment. -/
theorem randomEnvironmentLeftPathMass_pos
    (hW : W.IsElliptic) (x : ℤ) :
    ∀ n : ℕ,
      0 <
        ((discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) x)
          ({x - n} : Set ℤ) := by
  intro n
  induction n generalizing x with
  | zero =>
      -- Proof comment: the zero-step kernel again charges the starting point with mass `1`.
      rw [pow_zero]
      simpa using!
        (show 0 < (Kernel.id x) ({x} : Set ℤ) by
          rw [Kernel.id_apply]
          simp)
  | succ n ih =>
      have hrest :
          0 <
            ((discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) x)
              ({x - n} : Set ℤ) := ih x
      have hleftprob : 0 < ((1 : ℝ≥0) - W.rightJumpProb (x - n) : ℝ≥0) := by
        exact tsub_pos_iff_lt.2 (hW.lt_one (x - n))
      have hlast :
          0 < (discreteMatrixKernel (randomEnvironmentTransitionMatrix W)) (x - n)
              ({x - (n + 1)} : Set ℤ) := by
            have hendpoint : x - ((n : ℤ) + 1) = (x - n) - 1 := by omega
            rw [discreteMatrixKernel_apply_singleton, hendpoint, randomEnvironmentTransitionMatrix_left]
            simpa [ENNReal.coe_sub] using hleftprob
      exact rwreKernel_singleton_pos_succ hrest hlast

/-- The elliptic RWRE kernel on `ℤ` is irreducible because every
target can be reached by a monotone path of right or left jumps with strictly positive mass. -/
theorem randomEnvironmentKernel_isIrreducible
    (hW : W.IsElliptic) :
    Kernel.IsIrreducible (Measure.count : Measure ℤ)
      (discreteMatrixKernel (randomEnvironmentTransitionMatrix W)) := by
  refine ⟨?_⟩
  intro A hA hcount x
  have hA_nonempty : A.Nonempty := by
    by_contra hA_empty
    simp [Set.not_nonempty_iff_eq_empty.mp hA_empty] at hcount
  rcases hA_nonempty with ⟨y, hyA⟩
  by_cases hxy : x ≤ y
  · let n : ℕ := Int.toNat (y - x)
    have hn : (n : ℤ) = y - x := by
      dsimp [n]
      exact Int.toNat_of_nonneg (sub_nonneg.mpr hxy)
    have hy : y = x + n := by
      omega
    refine ⟨n, ?_⟩
    have hsingleton :
        0 <
          ((discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) x)
            ({y} : Set ℤ) := by
      simpa [hy] using randomEnvironmentRightPathMass_pos hW x n
    exact lt_of_lt_of_le hsingleton (measure_mono (Set.singleton_subset_iff.mpr hyA))
  · let n : ℕ := Int.toNat (x - y)
    have hn : (n : ℤ) = x - y := by
      dsimp [n]
      exact Int.toNat_of_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hxy)))
    have hy : y = x - n := by
      omega
    refine ⟨n, ?_⟩
    have hsingleton :
        0 <
          ((discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) x)
            ({y} : Set ℤ) := by
      simpa [hy] using randomEnvironmentLeftPathMass_pos hW x n
    exact lt_of_lt_of_le hsingleton (measure_mono (Set.singleton_subset_iff.mpr hyA))

/-- In an elliptic environment every integer is hit from any starting site with positive
probability at some strictly positive time. Distinct sites are connected by monotone
nearest-neighbor paths and a two-step excursion returns to the starting site. -/
theorem randomEnvironmentEverHitsProbability_pos
    {P : ℤ → ProbabilityMeasure Ω} {X : ℕ → Ω → ℤ}
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X]
    (hW : W.IsElliptic) (x y : ℤ) :
    0 < everHitsProbability P X x y := by
  let κ := discreteMatrixKernel (randomEnvironmentTransitionMatrix W)
  let hReal :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X :=
    inferInstance
  have hhitEvent :
      0 <
        (P x : Measure Ω) {ω | ∃ n : ℕ, 0 < n ∧ X n ω = y} := by
    by_cases hxy : x = y
    · -- Proof comment: if the target is the start state, a one-step excursion to the right and a
      -- one-step return to the left yield a positive-time return event.
      subst y
      have hmassStep :
          0 < ((κ ^ 1) x) ({x + 1} : Set ℤ) := by
        simpa [κ, pow_one] using randomEnvironmentRightPathMass_pos (W := W) hW x 1
      have hbackStep :
          0 < κ (x + 1) ({x} : Set ℤ) := by
        simpa [κ] using randomEnvironmentLeftPathMass_pos (W := W) hW (x + 1) 1
      have hmass :
          0 < ((κ ^ 2) x) ({x} : Set ℤ) := by
        simpa [pow_succ, pow_one, κ] using rwreKernel_singleton_pos_succ hmassStep hbackStep
      have hstep :
          0 < (P x : Measure Ω) {ω | X 2 ω = x} := by
        have hpreimage : {ω | X 2 ω = x} = X 2 ⁻¹' ({x} : Set ℤ) := by
          ext ω
          simp
        rw [hpreimage]
        rw [← Measure.map_apply (hReal.measurable_process 2) (measurableSet_singleton x)]
        rw [hReal.transition_eq x 2]
        simpa [κ] using hmass
      have hsubset :
          {ω | X 2 ω = x} ⊆ {ω | ∃ n : ℕ, 0 < n ∧ X n ω = x} := by
        intro ω hω
        exact ⟨2, by decide, hω⟩
      exact lt_of_lt_of_le hstep (measure_mono hsubset)
    · by_cases hxy_order : x ≤ y
      · -- Proof comment: when `y` lies to the right of `x`, the monotone rightward path from
        -- `x` to `y` has positive mass and sits inside the positive-time hit event.
        let n : ℕ := Int.toNat (y - x)
        have hn : (n : ℤ) = y - x := by
          dsimp [n]
          exact Int.toNat_of_nonneg (sub_nonneg.mpr hxy_order)
        have hy : y = x + n := by
          omega
        have hn_pos : 0 < n := by
          apply Nat.pos_iff_ne_zero.mpr
          intro hn_zero
          have : y = x := by
            omega
          exact hxy this.symm
        have hmass :
            0 < ((κ ^ n) x) ({y} : Set ℤ) := by
          simpa [κ, hy] using randomEnvironmentRightPathMass_pos (W := W) hW x n
        have hstep :
            0 < (P x : Measure Ω) {ω | X n ω = y} := by
          have hpreimage : {ω | X n ω = y} = X n ⁻¹' ({y} : Set ℤ) := by
            ext ω
            simp
          rw [hpreimage]
          rw [← Measure.map_apply (hReal.measurable_process n) (measurableSet_singleton y)]
          rw [hReal.transition_eq x n]
          simpa [κ] using hmass
        have hsubset :
            {ω | X n ω = y} ⊆ {ω | ∃ m : ℕ, 0 < m ∧ X m ω = y} := by
          intro ω hω
          exact ⟨n, hn_pos, hω⟩
        exact lt_of_lt_of_le hstep (measure_mono hsubset)
      · -- Proof comment: when `y` lies to the left of `x`, the monotone leftward path plays the
        -- same role.
        let n : ℕ := Int.toNat (x - y)
        have hxy_lt : y < x := lt_of_not_ge hxy_order
        have hn : (n : ℤ) = x - y := by
          dsimp [n]
          exact Int.toNat_of_nonneg (sub_nonneg.mpr (le_of_lt hxy_lt))
        have hy : y = x - n := by
          omega
        have hn_pos : 0 < n := by
          apply Nat.pos_iff_ne_zero.mpr
          intro hn_zero
          have : y = x := by
            omega
          exact hxy this.symm
        have hmass :
            0 < ((κ ^ n) x) ({y} : Set ℤ) := by
          simpa [κ, hy] using randomEnvironmentLeftPathMass_pos (W := W) hW x n
        have hstep :
            0 < (P x : Measure Ω) {ω | X n ω = y} := by
          have hpreimage : {ω | X n ω = y} = X n ⁻¹' ({y} : Set ℤ) := by
            ext ω
            simp
          rw [hpreimage]
          rw [← Measure.map_apply (hReal.measurable_process n) (measurableSet_singleton y)]
          rw [hReal.transition_eq x n]
          simpa [κ] using hmass
        have hsubset :
            {ω | X n ω = y} ⊆ {ω | ∃ m : ℕ, 0 < m ∧ X m ω = y} := by
          intro ω hω
          exact ⟨n, hn_pos, hω⟩
        exact lt_of_lt_of_le hstep (measure_mono hsubset)
  have hhit_ne_top :
      (P x : Measure Ω) {ω | ∃ n : ℕ, 0 < n ∧ X n ω = y} ≠ ⊤ := by
    have hle_univ :
        (P x : Measure Ω) {ω | ∃ n : ℕ, 0 < n ∧ X n ω = y} ≤
          (P x : Measure Ω) Set.univ := by
      exact measure_mono (by intro ω hω; simp)
    have hle : (P x : Measure Ω) {ω | ∃ n : ℕ, 0 < n ∧ X n ω = y} ≤ 1 := by
      simpa using hle_univ
    exact ne_of_lt (lt_of_le_of_lt hle (by simp))
  -- Proof comment: convert the positive probability of the hit event back to the Chapter 17
  -- ever-hit probability.
  rw [everHitsProbability_def]
  exact ENNReal.toReal_pos hhitEvent.ne' hhit_ne_top

/-- In an elliptic environment every integer is hit from zero with positive probability
at some strictly positive time, including the return to zero. -/
theorem randomEnvironmentEverHitsProbability_pos_from_zero
    {P : ℤ → ProbabilityMeasure Ω} {X : ℕ → Ω → ℤ}
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X]
    (hW : W.IsElliptic) (k : ℤ) :
    0 < everHitsProbability P X 0 k :=
  randomEnvironmentEverHitsProbability_pos hW 0 k

end EnvironmentSeries

section EnvironmentPath

variable (W : RandomEnvironment) (P : ℤ → ProbabilityMeasure Ω) (X : ℕ → Ω → ℤ)
variable [IsMarkovProcessRealization
  (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X]

/-- Under the RWRE realization, every increment is almost surely one of
the two nearest-neighbor steps `+1` or `-1`. -/
theorem randomEnvironmentWalk_ae_nearestNeighbor
    (W : RandomEnvironment)
    [IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X]
    (x : ℤ) :
    ∀ᵐ ω ∂(P x : Measure Ω),
      ∀ n : ℕ, X (n + 1) ω = X n ω + 1 ∨ X (n + 1) ω = X n ω - 1 := by
  let hReal :
      IsMarkovProcessRealization
        (fun n : ℕ ↦ discreteMatrixKernel (randomEnvironmentTransitionMatrix W) ^ n) P X :=
    inferInstance
  rw [ae_all_iff]
  intro n
  let bad : Set Ω := {ω | ¬ (X (n + 1) ω = X n ω + 1 ∨ X (n + 1) ω = X n ω - 1)}
  let badFiber : ℤ → ℤ → Set Ω := fun y z ↦
    if z = y + 1 ∨ z = y - 1 then
      ∅
    else
      {ω | X n ω = y ∧ X (n + 1) ω = z}
  have hbad_union :
      bad = ⋃ y : ℤ, ⋃ z : ℤ, badFiber y z := by
    ext ω
    constructor
    · intro hω
      refine Set.mem_iUnion.2 ⟨X n ω, ?_⟩
      refine Set.mem_iUnion.2 ⟨X (n + 1) ω, ?_⟩
      have hnot_adj :
          ¬ (X (n + 1) ω = X n ω + 1 ∨ X (n + 1) ω = X n ω - 1) := hω
      simp [badFiber, hnot_adj, hω]
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨y, hy⟩
      rcases Set.mem_iUnion.1 hy with ⟨z, hz⟩
      by_cases hadj : z = y + 1 ∨ z = y - 1
      · simp [badFiber, hadj] at hz
      · have hz' : X n ω = y ∧ X (n + 1) ω = z := by
            simpa [badFiber, hadj] using hz
        have hyz_right : z ≠ y + 1 := by
          intro hEq
          exact hadj (Or.inl hEq)
        have hyz_left : z ≠ y - 1 := by
          intro hEq
          exact hadj (Or.inr hEq)
        simp [bad, hz'.1, hz'.2, hyz_right, hyz_left]
  have hbad_meas : MeasurableSet bad := by
    rw [hbad_union]
    refine MeasurableSet.iUnion fun y ↦ ?_
    refine MeasurableSet.iUnion fun z ↦ ?_
    by_cases hadj : z = y + 1 ∨ z = y - 1
    · simp [badFiber, hadj]
    · have hXn :
          MeasurableSet {ω | X n ω = y} := by
        simpa [Set.preimage] using
          hReal.measurable_process n (MeasurableSet.singleton y)
      have hXsucc :
          MeasurableSet {ω | X (n + 1) ω = z} := by
        simpa [Set.preimage] using
          hReal.measurable_process (n + 1) (MeasurableSet.singleton z)
      have hpairMeas :
          MeasurableSet {ω | X n ω = y ∧ X (n + 1) ω = z} := by
        have hpairEq :
            {ω | X n ω = y ∧ X (n + 1) ω = z} =
              ({ω | X n ω = y} ∩ {ω | X (n + 1) ω = z}) := by
          ext ω
          simp
        rw [hpairEq]
        exact hXn.inter hXsucc
      simpa [badFiber, hadj] using hpairMeas
  have hbad_zero :
      (P x : Measure Ω) bad = 0 := by
    rw [hbad_union]
    have hbad_le_zero :
        (P x : Measure Ω) (⋃ y : ℤ, ⋃ z : ℤ, badFiber y z) ≤ 0 := by
      calc
      (P x : Measure Ω) (⋃ y : ℤ, ⋃ z : ℤ, badFiber y z)
          ≤ ∑' y : ℤ, (P x : Measure Ω) (⋃ z : ℤ, badFiber y z) := by
            simpa using
              (measure_iUnion_le (μ := (P x : Measure Ω))
                (s := fun y : ℤ ↦ ⋃ z : ℤ, badFiber y z))
      _ ≤ ∑' y : ℤ, ∑' z : ℤ, (P x : Measure Ω) (badFiber y z) := by
            refine ENNReal.tsum_le_tsum ?_
            intro y
            simpa using
              (measure_iUnion_le (μ := (P x : Measure Ω))
                (s := fun z : ℤ ↦ badFiber y z))
      _ = ∑' y : ℤ, ∑' z : ℤ, 0 := by
            refine tsum_congr ?_
            intro y
            refine tsum_congr ?_
            intro z
            by_cases hadj : z = y + 1 ∨ z = y - 1
            · simp [badFiber, hadj]
            · have hpair :
                (P x : Measure Ω) {ω | X n ω = y ∧ X (n + 1) ω = z} =
                  randomEnvironmentTransitionMatrix W y z *
                    (P x : Measure Ω) (X n ⁻¹' ({y} : Set ℤ)) := by
                  simpa only [pow_one, discreteMatrixKernel_apply_singleton] using
                    hReal.measure_twoTime_singleton x n 1 y z
              have hmatrix : randomEnvironmentTransitionMatrix W y z = 0 := by
                have hyz_right : z ≠ y + 1 := by
                  intro hEq
                  exact hadj (Or.inl hEq)
                have hyz_left : z ≠ y - 1 := by
                  intro hEq
                  exact hadj (Or.inr hEq)
                simp [randomEnvironmentTransitionMatrix, hyz_right, hyz_left]
              simp [badFiber, hadj, hpair, hmatrix]
      _ = 0 := by simp
    exact le_antisymm hbad_le_zero bot_le
  have hbad_ae : badᶜ ∈ ae (P x : Measure Ω) := compl_mem_ae_iff.2 hbad_zero
  classical
  filter_upwards [hbad_ae] with ω hω
  have hω' :
      ¬¬ (X (n + 1) ω = X n ω + 1 ∨ X (n + 1) ω = X n ω - 1) := by
    simpa [bad] using hω
  exact not_not.mp hω'

end EnvironmentPath

end ProbabilityTheory
