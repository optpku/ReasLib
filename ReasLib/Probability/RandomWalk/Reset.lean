/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.Kernel.MatrixAction
public import ReasLib.Probability.TransitionMatrix
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariant measures for the reset walk

From state `n`, the walk moves to `n + 1` with probability `p n` and
otherwise resets to zero. The balance equations make the invariant mass
at `n` equal to the mass at zero times the product of the upward
probabilities before `n`.

An invariant measure with positive finite mass at zero exists exactly
when the infinite product of upward probabilities vanishes. An invariant
measure with positive mass at zero and finite total mass exists exactly
when the prefix products are summable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory Topology

noncomputable section

namespace ProbabilityTheory

/-- A reset-walk parameter sequence is a sequence of one-step upward-jump probabilities `p_n`
lying in the interval `[0, 1]`. -/
@[expose] def IsResetWalkProbabilitySequence (p : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 0 ≤ p n ∧ p n ≤ 1

/-- The reset-walk parameters consist of a probability sequence `(p_n)` for the upward move
`n ↦ n + 1`, with reset probability `1 - p_n`. -/
abbrev ResetWalkParameters := {p : ℕ → ℝ // IsResetWalkProbabilitySequence p}

/-- A reset-walk parameter acts as its underlying sequence of upward-jump probabilities. -/
@[expose] instance instCoeFunResetWalkParameters : CoeFun ResetWalkParameters (fun _ ↦ ℕ → ℝ) :=
  ⟨Subtype.val⟩

/-- The stochastic transition matrix of the upward-jump/reset-to-zero chain determined by the
probability sequence `(p_n)`. -/
@[expose] def resetWalkTransitionMatrix (p : ResetWalkParameters) : ℕ → ℕ → ℝ≥0∞ :=
  fun x y ↦
    if y = x + 1 then
      ENNReal.ofReal (p x)
    else if y = 0 then
      ENNReal.ofReal (1 - p x)
    else
      0

-- Proof sketch: unfold `resetWalkTransitionMatrix`; this is exactly the piecewise definition of
-- the one-step probabilities.
/-- A reset-walk matrix entry is the upward-jump probability, the reset probability, or zero
according to the target. -/
theorem resetWalkTransitionMatrix_apply (p : ResetWalkParameters) (x y : ℕ) :
    resetWalkTransitionMatrix p x y =
      if y = x + 1 then ENNReal.ofReal (p x) else
        if y = 0 then ENNReal.ofReal (1 - p x) else 0 := rfl

-- Proof sketch: for the row at `x`, only the entries at `x + 1` and `0` are nonzero, and their
-- masses are `p_x` and `1 - p_x`, which add up to `1`.
/-- The reset-walk transition matrix is stochastic. -/
theorem resetWalkTransitionMatrix_isStochasticMatrix (p : ResetWalkParameters) :
    IsStochasticMatrix (resetWalkTransitionMatrix p) := by
  intro x
  have hp_nonneg : 0 ≤ p x := (p.property x).1
  have hp_le_one : p x ≤ 1 := (p.property x).2
  have hxsucc : x + 1 ≠ 0 := Nat.succ_ne_zero x
  have hdecomp :
      ∀ y : ℕ,
        resetWalkTransitionMatrix p x y =
          (if y = x + 1 then ENNReal.ofReal (p x) else 0) +
            (if y = 0 then ENNReal.ofReal (1 - p x) else 0) := by
    intro y
    by_cases hysucc : y = x + 1
    · simp [resetWalkTransitionMatrix, hysucc, hxsucc]
    · by_cases hy0 : y = 0
      · simp [resetWalkTransitionMatrix, hysucc, hy0]
      · simp [resetWalkTransitionMatrix, hysucc, hy0]
  -- Proof comment: the only nonzero entries in row `x` occur at `x + 1` and `0`.
  calc
    ∑' y : ℕ, resetWalkTransitionMatrix p x y
      = ∑' y : ℕ,
          ((if y = x + 1 then ENNReal.ofReal (p x) else 0) +
            (if y = 0 then ENNReal.ofReal (1 - p x) else 0)) := by
          refine tsum_congr fun y ↦ hdecomp y
    _ = (∑' y : ℕ, if y = x + 1 then ENNReal.ofReal (p x) else 0) +
          ∑' y : ℕ, if y = 0 then ENNReal.ofReal (1 - p x) else 0 := by
          rw [ENNReal.tsum_add]
    _ = ENNReal.ofReal (p x) + ENNReal.ofReal (1 - p x) := by
          simp [tsum_eq_single, hxsucc]
    _ = ENNReal.ofReal (p x + (1 - p x)) := by
          simpa [add_assoc] using
            (ENNReal.ofReal_add hp_nonneg (sub_nonneg.mpr hp_le_one)).symm
    _ = 1 := by
          simp

/-- The discrete kernel that jumps from `x` to `x + 1` with probability `p x` and otherwise
resets to `0`. -/
@[expose] def resetWalkKernel (p : ResetWalkParameters) : Kernel ℕ ℕ :=
  discreteMatrixKernel (resetWalkTransitionMatrix p)

/-- The reset-walk kernel carries the canonical Markov-kernel instance. -/
instance instIsMarkovKernelResetWalkKernel (p : ResetWalkParameters) : IsMarkovKernel (resetWalkKernel p) :=
  discreteMatrixKernel_isMarkovKernel _ (resetWalkTransitionMatrix_isStochasticMatrix p)

/-- The finite prefix product `∏_{k=0}^{n-1} p_k`. -/
@[expose] def resetWalkPrefixProduct (p : ResetWalkParameters) (n : ℕ) : ℝ :=
  Finset.prod (Finset.range n) p

-- Proof sketch: every factor `p_k` is nonnegative, so the finite product is nonnegative.
/-- The reset-walk prefix products are nonnegative. -/
theorem resetWalkPrefixProduct_nonneg (p : ResetWalkParameters) (n : ℕ) :
    0 ≤ resetWalkPrefixProduct p n := by
  -- Proof comment: every factor `p k` lies in `[0, 1]`, so the finite product is nonnegative.
  exact Finset.prod_nonneg fun k _ ↦ (p.property k).1

/-- If every step probability `p_n` is strictly positive, then every
finite prefix product is strictly positive as well. -/
lemma resetWalkPrefixProduct_pos
    (p : ResetWalkParameters) (hp : ∀ n : ℕ, 0 < p n) (n : ℕ) :
    0 < resetWalkPrefixProduct p n := by
  -- Proof comment: the prefix product is a finite product of strictly positive factors.
  exact Finset.prod_pos fun k _ ↦ hp k

/-- The `ℝ≥0∞`-valued prefix product attached to the reset walk. -/
@[expose] def resetWalkPrefixProductENNReal (p : ResetWalkParameters) (n : ℕ) : ℝ≥0∞ :=
  ((show NNReal from ⟨resetWalkPrefixProduct p n, resetWalkPrefixProduct_nonneg p n⟩) : ℝ≥0∞)

/-- The `ℝ≥0∞` prefix product is just the `ofReal` image of the
underlying nonnegative real product. -/
lemma resetWalkPrefixProductENNReal_eq_ofReal
    (p : ResetWalkParameters) (n : ℕ) :
    resetWalkPrefixProductENNReal p n = ENNReal.ofReal (resetWalkPrefixProduct p n) := by
  -- Proof comment: both sides are the canonical `ℝ≥0∞` coercion of the same nonnegative real.
  exact
    (ENNReal.coe_nnreal_eq
      (show NNReal from ⟨resetWalkPrefixProduct p n, resetWalkPrefixProduct_nonneg p n⟩))

-- Proof sketch: unfold `resetWalkPrefixProduct`; the empty product equals `1`.
/-- The zeroth prefix product is `1`. -/
theorem resetWalkPrefixProduct_zero (p : ResetWalkParameters) :
    resetWalkPrefixProduct p 0 = 1 := by
  simp [resetWalkPrefixProduct]

-- Proof sketch: unfold `resetWalkPrefixProduct`; extending the range from `n` to `n + 1`
-- multiplies by the new factor `p n`.
/-- The prefix products satisfy the one-step recursion `a_{n+1} = a_n p_n`. -/
theorem resetWalkPrefixProduct_succ (p : ResetWalkParameters) (n : ℕ) :
    resetWalkPrefixProduct p (n + 1) = resetWalkPrefixProduct p n * p n := by
  simp [resetWalkPrefixProduct, Finset.prod_range_succ]

/-- The series `M = ∑_{n=0}^∞ ∏_{k=0}^{n-1} p_k` attached to the chain, taken in `ℝ≥0∞` so that
divergent cases retain the value `∞`. -/
@[expose] def resetWalkMassSeries (p : ResetWalkParameters) : ℝ≥0∞ :=
  ∑' n : ℕ, resetWalkPrefixProductENNReal p n

-- Proof sketch: unfold `resetWalkMassSeries`; it is defined as the `ℝ≥0∞`-sum of the
-- prefix-product sequence.
/-- The extended mass series is the `ℝ≥0∞`-sum of the reset-walk prefix products. -/
theorem resetWalkMassSeries_eq_tsum (p : ResetWalkParameters) :
    resetWalkMassSeries p = ∑' n : ℕ, resetWalkPrefixProductENNReal p n := rfl

/-- If the real reset-walk prefix products are summable, their extended nonnegative
mass series is finite. -/
lemma resetWalkMassSeries_lt_top_of_summable_prefixProduct
    (p : ResetWalkParameters) (h : Summable (resetWalkPrefixProduct p)) :
    resetWalkMassSeries p < ∞ := by
  have hnn := (NNReal.summable_mk (resetWalkPrefixProduct_nonneg p)).2 h
  rw [lt_top_iff_ne_top, resetWalkMassSeries_eq_tsum]
  simpa [resetWalkPrefixProductENNReal] using (ENNReal.tsum_coe_ne_top_iff_summable.2 hnn)

/-- The explicit singleton-mass profile `μ {n} = c ∏_{k < n} p_k` attached to an initial mass
`c`. -/
@[expose] def resetWalkInvariantMass (p : ResetWalkParameters) (c : ℝ≥0∞) : ℕ → ℝ≥0∞ :=
  fun n ↦ c * resetWalkPrefixProductENNReal p n

/-- The weighted counting measure on `ℕ` with singleton masses
`resetWalkInvariantMass p c`. -/
@[expose] def resetWalkInvariantMeasure (p : ResetWalkParameters) (c : ℝ≥0∞) : Measure ℕ :=
  Measure.count.withDensity (resetWalkInvariantMass p c)

-- Proof sketch: unfold `resetWalkInvariantMass`; the singleton mass at `n` is the initial mass
-- `c` multiplied by the prefix product up to `n - 1`.
/-- The explicit singleton-mass profile is given pointwise by the prefix-product formula. -/
theorem resetWalkInvariantMass_apply (p : ResetWalkParameters) (c : ℝ≥0∞) (n : ℕ) :
    resetWalkInvariantMass p c n = c * resetWalkPrefixProductENNReal p n := rfl

-- Proof sketch: on the discrete state space `ℕ`, `Measure.count.withDensity` evaluates on a
-- singleton `{n}` as the density value at `n`.
/-- The weighted counting measure `resetWalkInvariantMeasure p c` has singleton mass
`resetWalkInvariantMass p c n` at `{n}`. -/
theorem resetWalkInvariantMeasure_apply_singleton
    (p : ResetWalkParameters) (c : ℝ≥0∞) (n : ℕ) :
    resetWalkInvariantMeasure p c {n} = resetWalkInvariantMass p c n := by
  -- Proof comment: on the discrete state space `ℕ`, `withDensity` over counting measure
  -- evaluates a singleton by the density at that state.
  rw [resetWalkInvariantMeasure, withDensity_apply _ (measurableSet_singleton n),
    ← lintegral_indicator (measurableSet_singleton n), lintegral_count]
  simp [resetWalkInvariantMass]

/-- The `ℝ≥0∞`-valued prefix products satisfy the same one-step
recursion as the underlying real prefix products. -/
lemma resetWalkPrefixProductENNReal_succ
    (p : ResetWalkParameters) (n : ℕ) :
    resetWalkPrefixProductENNReal p (n + 1) =
      resetWalkPrefixProductENNReal p n * ENNReal.ofReal (p n) := by
  -- Proof comment: move the real recursion through `ENNReal.ofReal` using nonnegativity of both
  -- factors.
  have hleft :
      resetWalkPrefixProductENNReal p (n + 1) =
        ((show NNReal from
          ⟨resetWalkPrefixProduct p n * p n,
            mul_nonneg (resetWalkPrefixProduct_nonneg p n) (p.property n).1⟩) : ℝ≥0∞) := by
    simp [resetWalkPrefixProductENNReal, resetWalkPrefixProduct_succ]
  calc
    resetWalkPrefixProductENNReal p (n + 1)
      = ((show NNReal from
          ⟨resetWalkPrefixProduct p n * p n,
            mul_nonneg (resetWalkPrefixProduct_nonneg p n) (p.property n).1⟩) : ℝ≥0∞) := hleft
    _ = resetWalkPrefixProductENNReal p n * ENNReal.ofReal (p n) := by
          let a : NNReal := ⟨resetWalkPrefixProduct p n, resetWalkPrefixProduct_nonneg p n⟩
          let b : NNReal := ⟨p n, (p.property n).1⟩
          calc
            ((show NNReal from
                ⟨resetWalkPrefixProduct p n * p n,
                  mul_nonneg (resetWalkPrefixProduct_nonneg p n) (p.property n).1⟩) : ℝ≥0∞)
              = ((a * b : NNReal) : ℝ≥0∞) := by
                  rfl
            _ = (a : ℝ≥0∞) * (b : ℝ≥0∞) := by
                  simpa using (ENNReal.coe_mul a b)
            _ = (a : ℝ≥0∞) * ENNReal.ofReal (p n) := by
                  have hb : (b : ℝ≥0∞) = ENNReal.ofReal (p n) := by
                    exact ENNReal.coe_nnreal_eq b
                  rw [hb]
            _ = resetWalkPrefixProductENNReal p n * ENNReal.ofReal (p n) := by
                  simp [a, resetWalkPrefixProductENNReal]

/-- Evaluating the reset-walk transition matrix at target `0` produces
the reset probability `1 - p_y`. -/
lemma resetWalkTransitionMatrix_apply_zero
    (p : ResetWalkParameters) (y : ℕ) :
    resetWalkTransitionMatrix p y 0 = ENNReal.ofReal (1 - p y) := by
  -- Proof comment: `0` can never be the successor target `y + 1`, so only the reset branch
  -- remains.
  rw [resetWalkTransitionMatrix]
  simp

/-- The only incoming edge to `n + 1` comes from the predecessor `n`. -/
lemma resetWalkTransitionMatrix_apply_succ
    (p : ResetWalkParameters) (n y : ℕ) :
    resetWalkTransitionMatrix p y (n + 1) = if y = n then ENNReal.ofReal (p n) else 0 := by
  by_cases hy : y = n
  · -- Proof comment: at the predecessor `n`, the upward-jump branch contributes exactly `p_n`.
    subst hy
    simp [resetWalkTransitionMatrix]
  · -- Proof comment: away from the predecessor, neither the successor branch nor the reset branch
    -- reaches `n + 1`.
    have hsucc : n + 1 ≠ y + 1 := by
      intro h
      exact hy (Nat.succ.inj (by simpa [Nat.succ_eq_add_one] using h.symm))
    have hyn : n ≠ y := by
      simpa [eq_comm] using hy
    simp [resetWalkTransitionMatrix, hsucc, hy, hyn]

-- Proof sketch: evaluate the stationarity equation on singletons. The resulting recursion
-- `μ {n + 1} = p_n μ {n}` forces the singleton masses to match the explicit prefix-product
-- profile with `c = μ {0}`.
/-- Any invariant measure for the reset walk is determined by its singleton mass at `0` and the
prefix-product formula. -/
theorem invariant_singletonMass_eq_resetWalkInvariantMass
    (p : ResetWalkParameters) (μ : Measure ℕ) (hμ : Kernel.Invariant (resetWalkKernel p) μ)
    (n : ℕ) :
    μ {n} = resetWalkInvariantMass p (μ {0}) n := by
  have hbalance := (discreteMatrixKernel_invariant_iff (resetWalkTransitionMatrix p) μ).mp hμ
  induction n with
  | zero =>
      -- Proof comment: the explicit profile is normalized so that the zeroth singleton mass is
      -- exactly the chosen base mass `μ {0}`.
      change μ {0} = μ {0} * ((1 : NNReal) : ℝ≥0∞)
      simp
  | succ n ih =>
      -- Proof comment: at target `n + 1`, only the predecessor `n` can contribute incoming mass.
      calc
        μ ({n + 1} : Set ℕ)
          = ∑' y : ℕ, μ {y} * resetWalkTransitionMatrix p y (n + 1) := by
              symm
              exact hbalance (n + 1)
        _ = ∑' y : ℕ, μ {y} * (if y = n then ENNReal.ofReal (p n) else 0) := by
              refine tsum_congr fun y ↦ ?_
              rw [resetWalkTransitionMatrix_apply_succ]
        _ = μ {n} * ENNReal.ofReal (p n) := by
              simp [tsum_eq_single n]
        _ = resetWalkInvariantMass p (μ {0}) n * ENNReal.ofReal (p n) := by
              rw [ih]
        _ = resetWalkInvariantMass p (μ {0}) (n + 1) := by
              rw [resetWalkInvariantMass_apply, resetWalkInvariantMass_apply,
                resetWalkPrefixProductENNReal_succ, mul_assoc]

/-- The finite sum of prefix-product-weighted defects telescopes to `1 - ∏_{k < N} p_k`. -/
lemma resetWalkDefect_sum_eq_one_sub_prefixProduct
    (p : ResetWalkParameters) (N : ℕ) :
    Finset.sum (Finset.range N) (fun k ↦ (1 - p k) * resetWalkPrefixProduct p k) =
      1 - resetWalkPrefixProduct p N := by
  induction N with
  | zero =>
      -- Proof comment: the empty defect sum is `0`, and the zeroth prefix product is `1`.
      simp [resetWalkPrefixProduct_zero]
  | succ N ih =>
      -- Proof comment: add the next defect term and collapse the algebra with the prefix-product
      -- recursion `a_{N+1} = a_N p_N`.
      calc
        Finset.sum (Finset.range (N + 1)) (fun k ↦ (1 - p k) * resetWalkPrefixProduct p k)
          = Finset.sum (Finset.range N) (fun k ↦ (1 - p k) * resetWalkPrefixProduct p k) +
              (1 - p N) * resetWalkPrefixProduct p N := by
                rw [Finset.sum_range_succ]
        _ = 1 - resetWalkPrefixProduct p N + (1 - p N) * resetWalkPrefixProduct p N := by
              rw [ih]
        _ = 1 - (resetWalkPrefixProduct p N * p N) := by
              ring
        _ = 1 - resetWalkPrefixProduct p (N + 1) := by
              rw [resetWalkPrefixProduct_succ]

/-- The finite prefix products converge to the infinite product
`∏' n, p n`. -/
lemma resetWalkPrefixProduct_tendsto_tprod
    (p : ResetWalkParameters) :
    Filter.Tendsto (fun N : ℕ ↦ resetWalkPrefixProduct p N) Filter.atTop
      (𝓝 (∏' n : ℕ, p n)) := by
  let q : ℕ → NNReal := fun n ↦ ⟨p n, (p.property n).1⟩
  have hq_le_one : ∀ n : ℕ, q n ≤ 1 := fun n ↦ by
    exact (p.property n).2
  have hq_multipliable : Multipliable q := by
    -- Proof comment: nonnegative factors bounded by `1` are multipliable in `ℝ≥0`.
    let s : Set NNReal := Set.range fun t : Finset ℕ ↦ ∏ i ∈ t, q i
    have hs_nonempty : s.Nonempty := by
      refine ⟨1, ?_⟩
      refine ⟨∅, ?_⟩
      simp [s]
    have hs_bddBelow : BddBelow s := ⟨0, by
      rintro _ ⟨t, rfl⟩
      exact zero_le⟩
    refine ⟨sInf s, ?_⟩
    exact hasProd_of_isGLB_of_le_one _
      hq_le_one (isGLB_csInf hs_nonempty hs_bddBelow)
  have hq_real :
      Filter.Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range N, (q i : ℝ)) Filter.atTop
        (𝓝 (∏' n : ℕ, (q n : ℝ))) := by
    -- Proof comment: transport the convergent `ℝ≥0` product to `ℝ`.
    exact (hq_multipliable.map NNReal.toRealHom NNReal.continuous_coe).tendsto_prod_tprod_nat
  simpa [q, resetWalkPrefixProduct]
    using! hq_real

/-- The prefix-product-weighted defect series has sum `1 - ∏' n, p n`. -/
lemma resetWalkDefectHasSum
    (p : ResetWalkParameters) :
    HasSum (fun n : ℕ ↦ (1 - p n) * resetWalkPrefixProduct p n) (1 - ∏' n : ℕ, p n) := by
  have hdefect_nonneg : ∀ n : ℕ, 0 ≤ (1 - p n) * resetWalkPrefixProduct p n := fun n ↦ by
    exact mul_nonneg (sub_nonneg.mpr (p.property n).2) (resetWalkPrefixProduct_nonneg p n)
  rw [hasSum_iff_tendsto_nat_of_nonneg hdefect_nonneg]
  -- Proof comment: the finite telescope already identifies every partial sum.
  have hlimit :
      Filter.Tendsto (fun N : ℕ ↦ 1 - resetWalkPrefixProduct p N) Filter.atTop
        (𝓝 (1 - ∏' n : ℕ, p n)) :=
    tendsto_const_nhds.sub (resetWalkPrefixProduct_tendsto_tprod p)
  simpa [resetWalkDefect_sum_eq_one_sub_prefixProduct] using hlimit

/-- The infinite product `∏' p_n` is bounded above by every finite
prefix product. -/
lemma resetWalk_tprod_le_prefixProduct
    (p : ResetWalkParameters) (n : ℕ) :
    ∏' k : ℕ, p k ≤ resetWalkPrefixProduct p n := by
  have hdefect_nonneg : ∀ k : ℕ, 0 ≤ (1 - p k) * resetWalkPrefixProduct p k := fun k ↦ by
    exact mul_nonneg (sub_nonneg.mpr (p.property k).2) (resetWalkPrefixProduct_nonneg p k)
  have hpartial :
      Finset.sum (Finset.range n) (fun k ↦ (1 - p k) * resetWalkPrefixProduct p k) ≤
        ∑' k : ℕ, (1 - p k) * resetWalkPrefixProduct p k :=
    Summable.sum_le_tsum (Finset.range n) (fun k _ ↦ hdefect_nonneg k)
      (resetWalkDefectHasSum p).summable
  -- Proof comment: compare the finite and infinite telescope sums and then rearrange.
  rw [(resetWalkDefectHasSum p).tsum_eq, resetWalkDefect_sum_eq_one_sub_prefixProduct] at hpartial
  linarith

/-- If the infinite product `∏' p_n` is strictly positive, then the
defect series `∑ (1 - p_n)` is summable. -/
lemma summable_one_sub_of_resetWalk_tprod_pos
    (p : ResetWalkParameters) (hprod : 0 < ∏' n : ℕ, p n) :
    Summable (fun n : ℕ ↦ 1 - p n) := by
  have hscaled :
      Summable (fun n : ℕ ↦ (∏' k : ℕ, p k) * (1 - p n)) := by
    -- Proof comment: compare the scaled defect terms against the summable telescope series.
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg hprod.le (sub_nonneg.mpr (p.property n).2)) ?_
      (resetWalkDefectHasSum p).summable
    intro n
    calc
      (∏' k : ℕ, p k) * (1 - p n)
        ≤ resetWalkPrefixProduct p n * (1 - p n) := by
            exact mul_le_mul_of_nonneg_right
              (resetWalk_tprod_le_prefixProduct p n) (sub_nonneg.mpr (p.property n).2)
      _ = (1 - p n) * resetWalkPrefixProduct p n := by ring
  -- Proof comment: divide out the fixed positive factor `∏' p_n`.
  exact (summable_mul_left_iff (ne_of_gt hprod)).1 hscaled

-- Proof sketch: for the weighted counting measure with singleton masses
-- `c ∏_{k < n} p_k`, the singleton balance equation is automatic away from `0`. At `0`, the
-- stationarity equation becomes `c = c * (1 - ∏' n, p n)`, so vanishing of the infinite product
-- is exactly the remaining condition. Finiteness of `c` matters only for later finite-measure
-- statements, not for invariance itself.
/-- If the infinite product `∏' n, p n` vanishes, then the weighted counting measure with
singleton masses `c ∏_{k < n} p_k` is invariant for the reset-walk kernel. -/
theorem resetWalkInvariantMeasure_isInvariant
    (p : ResetWalkParameters) (c : ℝ≥0∞)
    (hprod : ∏' n : ℕ, p n = 0) :
    Kernel.Invariant (resetWalkKernel p) (resetWalkInvariantMeasure p c) := by
  apply (discreteMatrixKernel_invariant_iff (resetWalkTransitionMatrix p) _).2
  intro x
  cases x with
  | zero =>
      have hdefect_nonneg : ∀ n : ℕ, 0 ≤ (1 - p n) * resetWalkPrefixProduct p n := fun n ↦ by
        exact mul_nonneg (sub_nonneg.mpr (p.property n).2) (resetWalkPrefixProduct_nonneg p n)
      have hdefect_tsum :
          ∑' n : ℕ, ENNReal.ofReal ((1 - p n) * resetWalkPrefixProduct p n) =
            ENNReal.ofReal (1 - ∏' n : ℕ, p n) := by
        -- Proof comment: convert the real-valued defect `HasSum` into the `ℝ≥0∞` sum used by the
        -- singleton balance at state `0`.
        rw [← ENNReal.ofReal_tsum_of_nonneg hdefect_nonneg (resetWalkDefectHasSum p).summable,
          (resetWalkDefectHasSum p).tsum_eq]
      -- Proof comment: at state `0`, every row contributes its reset mass `(1 - p_y)`.
      calc
        ∑' y : ℕ,
            resetWalkInvariantMeasure p c {y} * resetWalkTransitionMatrix p y 0
          = ∑' y : ℕ, c * ENNReal.ofReal ((1 - p y) * resetWalkPrefixProduct p y) := by
              refine tsum_congr fun y ↦ ?_
              calc
                resetWalkInvariantMeasure p c {y} * resetWalkTransitionMatrix p y 0
                  = (c * resetWalkPrefixProductENNReal p y) * ENNReal.ofReal (1 - p y) := by
                      rw [resetWalkInvariantMeasure_apply_singleton, resetWalkInvariantMass_apply,
                        resetWalkTransitionMatrix_apply_zero]
                _ = c * ENNReal.ofReal (resetWalkPrefixProduct p y * (1 - p y)) := by
                      rw [mul_assoc]
                      congr 1
                      rw [resetWalkPrefixProductENNReal_eq_ofReal]
                      rw [ENNReal.ofReal_mul (resetWalkPrefixProduct_nonneg p y)]
                _ = c * ENNReal.ofReal ((1 - p y) * resetWalkPrefixProduct p y) := by
                      simp [mul_comm]
        _ = c * ∑' y : ℕ, ENNReal.ofReal ((1 - p y) * resetWalkPrefixProduct p y) := by
              rw [ENNReal.tsum_mul_left]
        _ = c * ENNReal.ofReal (1 - ∏' n : ℕ, p n) := by
              rw [hdefect_tsum]
        _ = c * resetWalkPrefixProductENNReal p 0 := by
              rw [resetWalkPrefixProductENNReal_eq_ofReal]
              simp [hprod, resetWalkPrefixProduct_zero]
        _ = resetWalkInvariantMeasure p c ({0} : Set ℕ) := by
              rw [resetWalkInvariantMeasure_apply_singleton, resetWalkInvariantMass_apply]

  | succ n =>
      -- Proof comment: at state `n + 1`, the only incoming edge comes from `n`.
      calc
        ∑' y : ℕ,
            resetWalkInvariantMeasure p c {y} * resetWalkTransitionMatrix p y (n + 1)
          = ∑' y : ℕ,
              resetWalkInvariantMeasure p c {y} *
                (if y = n then ENNReal.ofReal (p n) else 0) := by
                  refine tsum_congr fun y ↦ ?_
                  rw [resetWalkTransitionMatrix_apply_succ]
        _ = resetWalkInvariantMeasure p c {n} * ENNReal.ofReal (p n) := by
              simp [tsum_eq_single n]
        _ = c * resetWalkPrefixProductENNReal p (n + 1) := by
              rw [resetWalkInvariantMeasure_apply_singleton, resetWalkInvariantMass_apply,
                resetWalkPrefixProductENNReal_succ, mul_assoc]
        _ = resetWalkInvariantMeasure p c ({n + 1} : Set ℕ) := by
              rw [resetWalkInvariantMeasure_apply_singleton, resetWalkInvariantMass_apply]

/-- The weighted counting measure has total mass
`c * resetWalkMassSeries p`. -/
lemma resetWalkInvariantMeasure_univ
    (p : ResetWalkParameters) (c : ℝ≥0∞) :
    resetWalkInvariantMeasure p c Set.univ = c * resetWalkMassSeries p := by
  -- Proof comment: evaluate the weighted counting measure on `Set.univ` and rewrite the resulting
  -- counting integral as the `ℝ≥0∞` series of singleton masses.
  calc
    resetWalkInvariantMeasure p c Set.univ
      = ∫⁻ a in Set.univ, resetWalkInvariantMass p c a ∂Measure.count := by
          rw [resetWalkInvariantMeasure, withDensity_apply _ MeasurableSet.univ]
    _ = ∫⁻ a, resetWalkInvariantMass p c a ∂Measure.count := by
          simp
    _ = c * resetWalkMassSeries p := by
          rw [lintegral_count]
          simp [resetWalkInvariantMass, resetWalkMassSeries, ENNReal.tsum_mul_left, mul_comm,
            mul_left_comm, mul_assoc]

/-- Any invariant measure has total mass `μ {0} * resetWalkMassSeries p`
because its singleton masses are forced by the prefix-product recursion. -/
lemma invariantMeasure_univ_eq_singletonZero_mul_massSeries
    (p : ResetWalkParameters) (μ : Measure ℕ)
    (hμ : Kernel.Invariant (resetWalkKernel p) μ) :
    μ Set.univ = μ {0} * resetWalkMassSeries p := by
  have hEq : μ = resetWalkInvariantMeasure p (μ {0}) := by
    -- Proof comment: on the discrete state space `ℕ`, equality of all singleton masses fixes the
    -- whole measure.
    refine Measure.ext_of_singleton fun n ↦ ?_
    calc
      μ ({n} : Set ℕ) = resetWalkInvariantMass p (μ {0}) n := by
          simpa [resetWalkInvariantMass] using
            invariant_singletonMass_eq_resetWalkInvariantMass p μ hμ n
      _ = resetWalkInvariantMeasure p (μ {0}) ({n} : Set ℕ) := by
          rw [resetWalkInvariantMeasure_apply_singleton]
  have hunivEq :
      μ Set.univ = resetWalkInvariantMeasure p (μ {0}) Set.univ :=
    congrArg (fun ν : Measure ℕ ↦ ν Set.univ) hEq
  calc
    μ Set.univ = resetWalkInvariantMeasure p (μ {0}) Set.univ := hunivEq
    _ = μ {0} * resetWalkMassSeries p := resetWalkInvariantMeasure_univ p (μ {0})

-- Proof sketch: any invariant measure is determined by its singleton mass at `0`, and evaluating
-- the invariant equation at `{0}` shows that a positive finite value of `μ {0}` is possible
-- exactly when `∏' n, p n = 0`. Conversely, if the product vanishes then the weighted counting
-- measure with `c = 1` is invariant.
/-- For the chain on `ℕ` with transition probabilities
`p(x,x+1)=p_x` and `p(x,0)=1-p_x`, there exists an invariant measure with positive finite
singleton mass at `0` if and only if the infinite product `∏' n, p n` is `0`. -/
theorem exists_nontrivial_resetWalkInvariantMeasure_iff_tprod_eq_zero
    (p : ResetWalkParameters) :
    (∃ μ : Measure ℕ, 0 < μ {0} ∧ μ {0} < ∞ ∧ Kernel.Invariant (resetWalkKernel p) μ) ↔
      ∏' n : ℕ, p n = 0 := by
  constructor
  · rintro ⟨μ, hμ0_pos, hμ0_lt_top, hμinv⟩
    have hbalance0 := (discreteMatrixKernel_invariant_iff (resetWalkTransitionMatrix p) μ).mp hμinv 0
    have hdefect_nonneg : ∀ n : ℕ, 0 ≤ (1 - p n) * resetWalkPrefixProduct p n := fun n ↦ by
      exact mul_nonneg (sub_nonneg.mpr (p.property n).2) (resetWalkPrefixProduct_nonneg p n)
    have hdefect_tsum :
        ∑' n : ℕ, ENNReal.ofReal ((1 - p n) * resetWalkPrefixProduct p n) =
          ENNReal.ofReal (1 - ∏' n : ℕ, p n) := by
      -- Proof comment: this is the `ℝ≥0∞` version of the infinite telescope.
      rw [← ENNReal.ofReal_tsum_of_nonneg hdefect_nonneg (resetWalkDefectHasSum p).summable,
        (resetWalkDefectHasSum p).tsum_eq]
    have hrewrite :
        ∑' y : ℕ, μ {y} * resetWalkTransitionMatrix p y 0 =
          μ {0} * ENNReal.ofReal (1 - ∏' n : ℕ, p n) := by
      -- Proof comment: rewrite each singleton mass through the explicit invariant-mass profile and
      -- then collapse the resulting defect series.
      calc
        ∑' y : ℕ, μ {y} * resetWalkTransitionMatrix p y 0
          = ∑' y : ℕ, μ {0} * ENNReal.ofReal ((1 - p y) * resetWalkPrefixProduct p y) := by
              refine tsum_congr fun y ↦ ?_
              calc
                μ {y} * resetWalkTransitionMatrix p y 0
                  = resetWalkInvariantMass p (μ {0}) y * resetWalkTransitionMatrix p y 0 := by
                      rw [← invariant_singletonMass_eq_resetWalkInvariantMass p μ hμinv y]
                _ = (μ {0} * resetWalkPrefixProductENNReal p y) * ENNReal.ofReal (1 - p y) := by
                      rw [resetWalkInvariantMass_apply, resetWalkTransitionMatrix_apply_zero]
                _ = μ {0} * ENNReal.ofReal (resetWalkPrefixProduct p y * (1 - p y)) := by
                      rw [mul_assoc]
                      congr 1
                      rw [resetWalkPrefixProductENNReal_eq_ofReal]
                      rw [ENNReal.ofReal_mul (resetWalkPrefixProduct_nonneg p y)]
                _ = μ {0} * ENNReal.ofReal ((1 - p y) * resetWalkPrefixProduct p y) := by
                      simp [mul_comm]
        _ = μ {0} * ∑' y : ℕ, ENNReal.ofReal ((1 - p y) * resetWalkPrefixProduct p y) := by
              rw [ENNReal.tsum_mul_left]
        _ = μ {0} * ENNReal.ofReal (1 - ∏' n : ℕ, p n) := by
              rw [hdefect_tsum]
    rw [hrewrite] at hbalance0
    have hfactor :
        μ {0} * ENNReal.ofReal (1 - ∏' n : ℕ, p n) = μ {0} * 1 := by
      simpa using hbalance0
    have hinner :
        ENNReal.ofReal (1 - ∏' n : ℕ, p n) = 1 :=
      (ENNReal.mul_right_inj hμ0_pos.ne' (ne_of_lt hμ0_lt_top)).mp hfactor
    have hone : 1 - ∏' n : ℕ, p n = 1 := by
      simpa using hinner
    linarith
  · intro hprod
    refine ⟨resetWalkInvariantMeasure p 1, ?_, ?_, resetWalkInvariantMeasure_isInvariant p 1 hprod⟩
    · -- Proof comment: choosing base mass `c = 1` gives positive singleton mass at `0`.
      have hmass0 : resetWalkInvariantMeasure p 1 ({0} : Set ℕ) = 1 := by
        rw [resetWalkInvariantMeasure_apply_singleton, resetWalkInvariantMass_apply]
        simp [resetWalkPrefixProduct_zero, resetWalkPrefixProductENNReal]
        rfl
      rw [hmass0]
      exact zero_lt_one
    · -- The initial singleton mass is the finite mass `1`.
      rw [resetWalkInvariantMeasure_apply_singleton, resetWalkInvariantMass_apply]
      simp [resetWalkPrefixProduct_zero, resetWalkPrefixProductENNReal] <;>
        exact ENNReal.coe_lt_top

-- Proof sketch: under `0 < p_n ≤ 1`, the logarithmic criterion for infinite products identifies
-- vanishing of `∏' n, p n` with divergence of the nonnegative defect series `∑ (1 - p_n)`.
/-- For strictly positive upward-jump probabilities, vanishing of the infinite product
is equivalent to divergence of the defect series
`∑ (1 - p_n)`. Here divergence is expressed as non-summability. -/
theorem resetWalk_tprod_eq_zero_iff_not_summable_one_sub
    (p : ResetWalkParameters) (hp : ∀ n : ℕ, 0 < p n) :
    (∏' n : ℕ, p n = 0) ↔ ¬ Summable (fun n : ℕ ↦ 1 - p n) := by
  constructor
  · intro hprod hsumm
    have hfactor_ne : ∀ n : ℕ, 1 + -(1 - p n) ≠ 0 := by
      intro n
      rw [show 1 + -(1 - p n) = p n by ring]
      exact ne_of_gt (hp n)
    have hnorm :
        Summable (fun n : ℕ ↦ ‖-(1 - p n)‖) := by
      simpa using hsumm.neg.norm
    have htprod_ne :
        ∏' n : ℕ, (1 + -(1 - p n)) ≠ 0 :=
      tprod_one_add_ne_zero_of_summable hfactor_ne hnorm
    have hprod' : ∏' n : ℕ, (1 + -(1 - p n)) = 0 := by
      simpa using hprod
    exact htprod_ne hprod'
  · intro hsumm
    by_contra hprod
    have hprod_ne : ∏' n : ℕ, p n ≠ 0 := hprod
    have hnonneg : 0 ≤ ∏' n : ℕ, p n :=
      ge_of_tendsto' (resetWalkPrefixProduct_tendsto_tprod p)
        (fun n ↦ resetWalkPrefixProduct_nonneg p n)
    have hpos : 0 < ∏' n : ℕ, p n :=
      lt_of_le_of_ne hnonneg hprod_ne.symm
    exact hsumm (summable_one_sub_of_resetWalk_tprod_pos p hpos)

-- Proof sketch: use the explicit formula `μ {n} = μ {0} * ∏_{k < n} p_k`; once the total mass is
-- finite, the singleton mass `μ {0}` is automatically finite, so finiteness of the whole measure
-- is equivalent to summability of the prefix-product sequence.
/-- There exists an invariant measure with positive mass at zero and finite total mass
exactly when the prefix-product series `∑ ∏_{k < n} p_k` converges. -/
theorem exists_resetWalkInvariantMeasure_iff_summable
    (p : ResetWalkParameters) :
    (∃ μ : Measure ℕ, 0 < μ {0} ∧ Kernel.Invariant (resetWalkKernel p) μ ∧ μ Set.univ < ∞) ↔
      Summable (resetWalkPrefixProduct p) := by
  constructor
  · rintro ⟨μ, hμ0_pos, hμinv, hμ_univ_lt_top⟩
    have hseries_lt_top : resetWalkMassSeries p < ∞ := by
      have hmass :
          μ {0} * resetWalkMassSeries p < ∞ := by
        simpa [invariantMeasure_univ_eq_singletonZero_mul_massSeries p μ hμinv] using hμ_univ_lt_top
      rcases (ENNReal.mul_lt_top_iff).mp hmass with hfinite | hμ0_zero | hseries_zero
      · exact hfinite.2
      · exact (hμ0_pos.ne' hμ0_zero).elim
      · simpa [hseries_zero]
    have hsummableNN :
        Summable (fun n : ℕ ↦
          (show NNReal from
            ⟨resetWalkPrefixProduct p n, resetWalkPrefixProduct_nonneg p n⟩)) := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      simpa [resetWalkMassSeries, resetWalkPrefixProductENNReal] using hseries_lt_top.ne
    -- Proof comment: the `ℝ≥0∞` mass series is exactly the `ℝ` series of the same nonnegative
    -- prefix products.
    simpa using! (NNReal.summable_coe.2 hsummableNN)
  · intro hsummable
    have hsummableNN :
        Summable (fun n : ℕ ↦
          (show NNReal from
            ⟨resetWalkPrefixProduct p n, resetWalkPrefixProduct_nonneg p n⟩)) := by
      simpa using! (NNReal.summable_mk (resetWalkPrefixProduct_nonneg p)).2 hsummable
    have hzero_tendstoNN :
        Filter.Tendsto
          (fun n : ℕ ↦
            (show NNReal from
              ⟨resetWalkPrefixProduct p n, resetWalkPrefixProduct_nonneg p n⟩))
          Filter.atTop (𝓝 0) :=
      NNReal.tendsto_atTop_zero_of_summable hsummableNN
    have hzero_tendsto :
        Filter.Tendsto (fun n : ℕ ↦ resetWalkPrefixProduct p n) Filter.atTop (𝓝 0) := by
      simpa using! (NNReal.tendsto_coe.2 hzero_tendstoNN)
    have hprod : ∏' n : ℕ, p n = 0 :=
      tendsto_nhds_unique (resetWalkPrefixProduct_tendsto_tprod p) hzero_tendsto
    have hmass_lt_top : resetWalkMassSeries p < ∞ := by
      rw [lt_top_iff_ne_top, resetWalkMassSeries_eq_tsum]
      simpa [resetWalkPrefixProductENNReal] using
        (ENNReal.tsum_coe_ne_top_iff_summable.2 hsummableNN)
    refine ⟨resetWalkInvariantMeasure p 1, ?_, resetWalkInvariantMeasure_isInvariant p 1 hprod, ?_⟩
    · -- Proof comment: again choose unit base mass at `0`.
      have hmass0 : resetWalkInvariantMeasure p 1 ({0} : Set ℕ) = 1 := by
        rw [resetWalkInvariantMeasure_apply_singleton, resetWalkInvariantMass_apply]
        simp [resetWalkPrefixProduct_zero, resetWalkPrefixProductENNReal]
        rfl
      rw [hmass0]
      exact zero_lt_one
    · -- Proof comment: finite total mass is exactly the finiteness of the mass series.
      simpa [resetWalkInvariantMeasure_univ] using hmass_lt_top

/-- Starting from `0`, the `n`-step kernel puts exactly the prefix
product mass on the singleton `{n}`. -/
lemma resetWalkKernelPow_apply_zero_singleton
    (p : ResetWalkParameters) (n : ℕ) :
    ((resetWalkKernel p ^ n) 0) ({n} : Set ℕ) = resetWalkPrefixProductENNReal p n := by
  induction n with
  | zero =>
      -- Proof comment: the time-zero kernel is the identity, so `{0}` has mass `1`.
      change (Kernel.id 0) ({0} : Set ℕ) = (1 : ℝ≥0∞)
      simp [Kernel.id_apply, resetWalkPrefixProductENNReal]
  | succ n ih =>
      have hpow :
          resetWalkKernel p ^ (n + 1) = resetWalkKernel p ∘ₖ (resetWalkKernel p ^ n) := by
        simpa [pow_one, Nat.one_add] using (ProbabilityTheory.Kernel.pow_add (resetWalkKernel p) 1 n)
      -- Proof comment: compose one more reset-walk step and keep only the predecessor `n`.
      calc
        ((resetWalkKernel p ^ (n + 1)) 0) ({n + 1} : Set ℕ)
          = (resetWalkKernel p ∘ₘ ((resetWalkKernel p ^ n) 0)) ({n + 1} : Set ℕ) := by
              rw [hpow, Kernel.comp_apply]
        _ = ∑' y : ℕ, ((resetWalkKernel p ^ n) 0) {y} * resetWalkTransitionMatrix p y (n + 1) := by
              simpa [resetWalkKernel, comp_discreteMatrixKernel_apply_singleton_eq_tsum]
      -- Route correction: the singleton computation needs the standard `tsum_eq_single` collapse.
      have hcollapse :
          ∑' y : ℕ, ((resetWalkKernel p ^ n) 0) {y} * resetWalkTransitionMatrix p y (n + 1) =
            ((resetWalkKernel p ^ n) 0) {n} * ENNReal.ofReal (p n) := by
        calc
          ∑' y : ℕ, ((resetWalkKernel p ^ n) 0) {y} * resetWalkTransitionMatrix p y (n + 1)
            = ∑' y : ℕ,
                ((resetWalkKernel p ^ n) 0) {y} *
                  (if y = n then ENNReal.ofReal (p n) else 0) := by
                    refine tsum_congr fun y ↦ ?_
                    rw [resetWalkTransitionMatrix_apply_succ]
          _ = ((resetWalkKernel p ^ n) 0) {n} * ENNReal.ofReal (p n) := by
                simp [tsum_eq_single n]
      exact hcollapse.trans (by rw [ih, resetWalkPrefixProductENNReal_succ])

/-- Each prefix product is bounded by the exponential of the negative cumulative defect. -/
lemma resetWalkPrefixProduct_le_exp_neg_sum_one_sub
    (p : ResetWalkParameters) (n : ℕ) :
    resetWalkPrefixProduct p n ≤
      Real.exp (-Finset.sum (Finset.range n) (fun k ↦ 1 - p k)) := by
  induction n with
  | zero =>
      -- Proof comment: both sides are `1` at the empty product / empty sum stage.
      simp [resetWalkPrefixProduct_zero]
  | succ n ih =>
      -- Route correction: instead of expanding the whole series comparison directly, first prove a
      -- pointwise multiplicative estimate and then feed it into `Summable.of_nonneg_of_le`.
      have hstep : p n ≤ Real.exp (-(1 - p n)) := by
        simpa using Real.one_sub_le_exp_neg (1 - p n)
      calc
        resetWalkPrefixProduct p (n + 1)
          = resetWalkPrefixProduct p n * p n := by
              rw [resetWalkPrefixProduct_succ]
        _ ≤ resetWalkPrefixProduct p n * Real.exp (-(1 - p n)) := by
              exact mul_le_mul_of_nonneg_left hstep (resetWalkPrefixProduct_nonneg p n)
        _ ≤ Real.exp (-Finset.sum (Finset.range n) (fun k ↦ 1 - p k)) *
              Real.exp (-(1 - p n)) := by
                exact mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ = Real.exp (-(Finset.sum (Finset.range n) (fun k ↦ 1 - p k) + (1 - p n))) := by
              rw [← Real.exp_add]
              congr 1
              ring
        _ = Real.exp (-Finset.sum (Finset.range (n + 1)) (fun k ↦ 1 - p k)) := by
              rw [Finset.sum_range_succ]

-- Proof sketch: compare `∏_{k < n} p_k` with the exponential bound
-- `exp (- ∑_{k < n} (1 - p_k))`; summability of the latter implies summability of the former.
/-- For strictly positive upward-jump probabilities, summability of the exponentials of the
negative cumulative defects implies summability of the prefix products. -/
theorem summable_resetWalkPrefixProduct_of_summable_exp_neg_sum_one_sub
    (p : ResetWalkParameters) (hp : ∀ n : ℕ, 0 < p n)
    (h : Summable (fun n : ℕ ↦ Real.exp (-Finset.sum (Finset.range n) (fun k ↦ 1 - p k)))) :
    Summable (resetWalkPrefixProduct p) := by
  have hp_nonneg : ∀ n : ℕ, 0 ≤ p n := fun n ↦ le_of_lt (hp n)
  -- Proof comment: the exponential majorant dominates every nonnegative prefix product
  -- term, so summability follows by comparison.
  refine Summable.of_nonneg_of_le (resetWalkPrefixProduct_nonneg p) ?_ h
  intro n
  exact resetWalkPrefixProduct_le_exp_neg_sum_one_sub p n

end ProbabilityTheory
