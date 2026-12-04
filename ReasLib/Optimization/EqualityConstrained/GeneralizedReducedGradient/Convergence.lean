module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import ReasLib.Optimization.EqualityConstrained.GeneralizedReducedGradient.SufficientDecrease
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Convergence of generalized reduced-gradient runs

For a nonterminating sufficient-decrease run with zero stopping tolerance,
the reduced-gradient norms tend to zero or the objective values tend to
`-∞`. The convergence theorem assumes twice continuously differentiable
objective and constraint maps, uniform bounds on the inverse basic
Jacobian blocks and reciprocal initial steplengths, and a uniform
acceptance threshold. Summing the objective drops controls the reduced
gradients when the objective values have a finite limit.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), as credited at the ReasBook project level.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Matrix.Norms.Frobenius

namespace GRGSufficientDecreaseMethod

variable {basicDim nonbasicDim : ℕ} {β : ℝ}

/-- If the objective values do not tend to `-∞`, then the
shifted sufficient-decrease objective tail converges to a finite lower bound. -/
lemma objectiveTailConverges_of_notAtBot
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hε : method.ε = 0)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot) :
    ∃ l : ℝ,
      Tendsto (fun k : ℕ ↦ method.objective (method.iterate (k + 1))) atTop (nhds l) ∧
        ∀ k : ℕ, l ≤ method.objective (method.iterate (k + 1)) := by
  have hanti : Antitone (fun k : ℕ ↦ method.objective (method.iterate (k + 1))) := by
    -- Convert one-step strict decrease into an antitone shifted tail.
    refine antitone_nat_of_succ_le fun k ↦ ?_
    exact (objectiveStrictDecrease_succ method hβ hε hNonterminating k).le
  rcases tendsto_atTop_of_antitone hanti with hbot | ⟨l, hl⟩
  · exact False.elim <| hObjective <| (Filter.tendsto_add_atTop_iff_nat 1).mp hbot
  · refine ⟨l, hl, ?_⟩
    intro N
    by_contra hLower
    let m : ℝ := (method.objective (method.iterate (N + 1)) + l) / 2
    have hObj_lt_m : method.objective (method.iterate (N + 1)) < m := by
      dsimp [m]
      linarith
    have hm_lt_l : m < l := by
      dsimp [m]
      linarith
    have hEventuallyUpper :
        ∀ᶠ k : ℕ in atTop, method.objective (method.iterate (k + 1)) < m := by
      -- Once the antitone tail drops below `m`, it stays below `m`.
      refine Filter.eventually_atTop.2 ⟨N, ?_⟩
      intro k hk
      exact lt_of_le_of_lt (hanti hk) hObj_lt_m
    have hEventuallyLower :
        ∀ᶠ k : ℕ in atTop, m < method.objective (method.iterate (k + 1)) := by
      -- The tail limit lies in every right neighborhood of `l`.
      exact hl.eventually (Ioi_mem_nhds hm_lt_l)
    rcases Filter.eventually_atTop.1 hEventuallyUpper with ⟨K₁, hK₁⟩
    rcases Filter.eventually_atTop.1 hEventuallyLower with ⟨K₂, hK₂⟩
    have hUpperAtMax :
        method.objective (method.iterate (max K₁ K₂ + 1)) < m :=
      hK₁ (max K₁ K₂) (le_max_left _ _)
    have hLowerAtMax :
        m < method.objective (method.iterate (max K₁ K₂ + 1)) :=
      hK₂ (max K₁ K₂) (le_max_right _ _)
    exact (not_lt_of_ge hUpperAtMax.le) hLowerAtMax

/-- The shifted sufficient-decrease objective drops
telescope exactly over `Finset.range (N + 1)`. -/
lemma objectiveDropSum_range_eq
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β) :
    ∀ N : ℕ,
      Finset.sum (Finset.range (N + 1))
        (fun i ↦ method.objective (method.iterate (i + 1)) -
          method.objective (method.iterate (i + 2))) =
        method.objective (method.iterate 1) - method.objective (method.iterate (N + 2)) := by
  intro N
  simpa [Nat.add_assoc] using
    (Finset.sum_range_sub' (fun i : ℕ ↦ method.objective (method.iterate (i + 1))) (N + 1))

/-- A uniform quadratic lower bound on the objective drops
forces the shifted reduced-gradient norms to converge to `0` on the non-`atBot` branch. -/
lemma tendsto_shiftedReducedGradientNorm_zero_of_objectiveDropLower
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hε : method.ε = 0)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot)
    (hDropLower :
      ∃ A ∈ Set.Ioi (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) →
          A * ‖method.reducedGradient k‖ ^ (2 : ℕ) ≤
            method.objective (method.iterate k) - method.objective (method.iterate (k + 1))) :
    Tendsto (fun i : ℕ ↦ ‖method.reducedGradient (i + 1)‖) atTop (nhds (0 : ℝ)) := by
  rcases objectiveTailConverges_of_notAtBot
      method hβ hε hNonterminating hObjective with
    ⟨l, hl, _hlower⟩
  rcases hDropLower with ⟨A, hApos, hDropLower⟩
  let drop : ℕ → ℝ := fun i ↦
    method.objective (method.iterate (i + 1)) - method.objective (method.iterate (i + 2))
  have hDropNonneg : ∀ i, 0 ≤ drop i := by
    intro i
    dsimp [drop]
    exact sub_nonneg.mpr
      (objectiveStrictDecrease_succ method hβ hε hNonterminating i).le
  have hTailObjective :
      Tendsto (fun N : ℕ ↦ method.objective (method.iterate (N + 2))) atTop (nhds l) := by
    -- Shift the convergent tail once more to match the telescoping identity.
    refine Tendsto.congr' ?_ (hl.comp (Filter.tendsto_add_atTop_nat 1))
    exact Filter.Eventually.of_forall fun N ↦ by simp [Nat.add_assoc]
  have hDropSumsShifted :
      Tendsto (fun N : ℕ ↦ Finset.sum (Finset.range (N + 1)) drop) atTop
        (nhds (method.objective (method.iterate 1) - l)) := by
    -- Telescope the finite sums and pass to the limit of the shifted tail objective values.
    have hGapTendsto :
        Tendsto
            (fun N : ℕ ↦
              method.objective (method.iterate 1) -
                method.objective (method.iterate (N + 2)))
            atTop
            (nhds (method.objective (method.iterate 1) - l)) :=
      tendsto_const_nhds.sub hTailObjective
    refine Tendsto.congr' ?_ hGapTendsto
    exact Filter.Eventually.of_forall fun N ↦
      (objectiveDropSum_range_eq method N).symm
  have hDropSums :
      Tendsto (fun N : ℕ ↦ Finset.sum (Finset.range N) drop) atTop
        (nhds (method.objective (method.iterate 1) - l)) := by
    -- Remove the harmless one-step shift so `hasSum_iff_tendsto_nat_of_nonneg` applies
    -- directly.
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hDropSumsShifted
  have hDropSummable : Summable drop := by
    exact
      ((hasSum_iff_tendsto_nat_of_nonneg hDropNonneg
        (method.objective (method.iterate 1) - l)).2 hDropSums).summable
  let scaledSq : ℕ → ℝ := fun i ↦ A * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ)
  have hScaledSqNonneg : ∀ i, 0 ≤ scaledSq i := by
    intro i
    dsimp [scaledSq]
    exact mul_nonneg (show 0 ≤ A from (show 0 < A from hApos).le) (by positivity)
  have hScaledSqLe : ∀ i, scaledSq i ≤ drop i := by
    intro i
    have hi : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    have hnext : method.active (i + 2) :=
      hNonterminating (i + 2) (Nat.succ_le_succ (Nat.zero_le (i + 1)))
    simpa [scaledSq, drop] using hDropLower (i + 1) hi hnext
  have hScaledSqSummable : Summable scaledSq := by
    exact Summable.of_nonneg_of_le hScaledSqNonneg hScaledSqLe hDropSummable
  have hAne : A ≠ 0 := (show 0 < A from hApos).ne'
  have hSqSummable :
      Summable (fun i ↦ ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ)) := by
    simpa [scaledSq] using (summable_mul_left_iff hAne).1 hScaledSqSummable
  have hSqTendstoZero :
      Tendsto (fun i ↦ ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ)) atTop (nhds (0 : ℝ)) := by
    exact Summable.tendsto_atTop_zero hSqSummable
  -- Recover the norm from its square by composing with `Real.sqrt`.
  have hSqrt :
      Tendsto
          ((fun x : ℝ ↦ Real.sqrt x) ∘ fun i ↦ ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
          atTop
          (nhds (0 : ℝ)) := by
    have hCont : ContinuousAt (fun x : ℝ ↦ Real.sqrt x) 0 :=
      Real.continuous_sqrt.continuousAt
    simpa using hCont.tendsto.comp hSqTendstoZero
  refine Tendsto.congr' ?_ hSqrt
  exact Filter.Eventually.of_forall fun i ↦ by
    rw [Function.comp]
    simpa [pow_two] using
      (Real.sqrt_sq_eq_abs ‖method.reducedGradient (i + 1)‖)

/-- If the shifted reduced-gradient norms fail to converge
to `0`, then some positive lower bound occurs frequently along the shifted tail. -/
private lemma frequently_shiftedReducedGradientNorm_ge_of_not_tendsto_zero
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (hNot :
      ¬ Tendsto (fun i : ℕ ↦ ‖method.reducedGradient (i + 1)‖) atTop (nhds (0 : ℝ))) :
    ∃ ε > 0, ∃ᶠ i : ℕ in atTop, ε ≤ ‖method.reducedGradient (i + 1)‖ := by
  -- Failure of metric convergence to `0` yields a positive lower bound infinitely often.
  rw [Metric.tendsto_nhds] at hNot
  push Not at hNot
  rcases hNot with ⟨ε, hε, hFreq⟩
  refine ⟨ε, hε, ?_⟩
  exact hFreq.mono fun i hi ↦ by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hi

/-- A mixed lower bound
`C * min (a * ‖g̃ₖ‖²) ‖g̃ₖ‖ ≤ f(xₖ) - f(xₖ₊₁)` on the shifted tail forces
`‖g̃ₖ‖ → 0` on the non-`atBot` branch. -/
lemma tendsto_shiftedNorm_zero_of_mixedDrop
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (a : ℝ)
    (ha : a ∈ Set.Ioi (0 : ℝ))
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hε : method.ε = 0)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot)
    (hDropLower :
      ∃ C ∈ Set.Ioi (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) →
          C *
              min
                (a * ‖method.reducedGradient k‖ ^ (2 : ℕ))
                (‖method.reducedGradient k‖) ≤
            method.objective (method.iterate k) - method.objective (method.iterate (k + 1))) :
    Tendsto (fun i : ℕ ↦ ‖method.reducedGradient (i + 1)‖) atTop (nhds (0 : ℝ)) := by
  rcases objectiveTailConverges_of_notAtBot
      method hβ hε hNonterminating hObjective with
    ⟨l, hl, _hlower⟩
  rcases hDropLower with ⟨C, hCpos, hDropLower⟩
  let drop : ℕ → ℝ := fun i ↦
    method.objective (method.iterate (i + 1)) - method.objective (method.iterate (i + 2))
  have hDropNonneg : ∀ i, 0 ≤ drop i := by
    intro i
    dsimp [drop]
    exact sub_nonneg.mpr
      (objectiveStrictDecrease_succ method hβ hε hNonterminating i).le
  have hTailObjective :
      Tendsto (fun N : ℕ ↦ method.objective (method.iterate (N + 2))) atTop (nhds l) := by
    -- Shift the convergent tail once more to match the telescoping identity.
    refine Tendsto.congr' ?_ (hl.comp (Filter.tendsto_add_atTop_nat 1))
    exact Filter.Eventually.of_forall fun N ↦ by simp [Nat.add_assoc]
  have hDropSumsShifted :
      Tendsto (fun N : ℕ ↦ Finset.sum (Finset.range (N + 1)) drop) atTop
        (nhds (method.objective (method.iterate 1) - l)) := by
    -- Telescope the shifted finite sums and pass to the limit of the tail objective values.
    have hGapTendsto :
        Tendsto
            (fun N : ℕ ↦
              method.objective (method.iterate 1) -
                method.objective (method.iterate (N + 2)))
            atTop
            (nhds (method.objective (method.iterate 1) - l)) :=
      tendsto_const_nhds.sub hTailObjective
    refine Tendsto.congr' ?_ hGapTendsto
    exact Filter.Eventually.of_forall fun N ↦ (objectiveDropSum_range_eq method N).symm
  have hDropSums :
      Tendsto (fun N : ℕ ↦ Finset.sum (Finset.range N) drop) atTop
        (nhds (method.objective (method.iterate 1) - l)) := by
    -- Remove the harmless one-step shift so `hasSum_iff_tendsto_nat_of_nonneg` applies directly.
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hDropSumsShifted
  have hDropSummable : Summable drop := by
    exact
      ((hasSum_iff_tendsto_nat_of_nonneg hDropNonneg
        (method.objective (method.iterate 1) - l)).2 hDropSums).summable
  let mixedTerm : ℕ → ℝ := fun i ↦
    C *
      min
        (a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
        (‖method.reducedGradient (i + 1)‖)
  have hMixedTermNonneg : ∀ i, 0 ≤ mixedTerm i := by
    intro i
    dsimp [mixedTerm]
    have hMinNonneg :
        0 ≤
          min
            (a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
            (‖method.reducedGradient (i + 1)‖) := by
      exact le_min
        (mul_nonneg (show 0 ≤ a from (show 0 < a from ha).le) (pow_nonneg (norm_nonneg _) _))
        (norm_nonneg _)
    exact mul_nonneg (show 0 ≤ C from (show 0 < C from hCpos).le) hMinNonneg
  have hMixedTermLe : ∀ i, mixedTerm i ≤ drop i := by
    intro i
    have hi : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    have hnext : method.active (i + 2) :=
      hNonterminating (i + 2) (Nat.succ_le_succ (Nat.zero_le (i + 1)))
    simpa [mixedTerm, drop] using hDropLower (i + 1) hi hnext
  have hMixedTermSummable : Summable mixedTerm := by
    exact Summable.of_nonneg_of_le hMixedTermNonneg hMixedTermLe hDropSummable
  have hCne : C ≠ 0 := (show 0 < C from hCpos).ne'
  have hMinTermSummable :
      Summable
        (fun i ↦
          min
            (a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
            (‖method.reducedGradient (i + 1)‖)) := by
    simpa [mixedTerm, mul_assoc] using
      (summable_mul_left_iff hCne).1 hMixedTermSummable
  have hMinTermTendstoZero :
      Tendsto
          (fun i ↦
            min
              (a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
              (‖method.reducedGradient (i + 1)‖))
          atTop
          (nhds (0 : ℝ)) := by
    exact Summable.tendsto_atTop_zero hMinTermSummable
  have hShiftedNorm :
      Tendsto (fun i : ℕ ↦ ‖method.reducedGradient (i + 1)‖) atTop (nhds (0 : ℝ)) := by
    by_contra hNotShifted
    obtain ⟨ε, hεpos, hFreq⟩ :=
      frequently_shiftedReducedGradientNorm_ge_of_not_tendsto_zero method hNotShifted
    let lowerBound : ℝ := min (a * ε ^ (2 : ℕ)) ε
    have hLowerBoundPos : 0 < lowerBound := by
      dsimp [lowerBound]
      exact lt_min (mul_pos (show 0 < a from ha) (pow_pos hεpos _)) hεpos
    have hFreqLower :
        ∃ᶠ i : ℕ in atTop,
          lowerBound ≤
            min
              (a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
              (‖method.reducedGradient (i + 1)‖) := by
      refine hFreq.mono fun i hi ↦ ?_
      dsimp [lowerBound]
      have hSqLe :
          a * ε ^ (2 : ℕ) ≤
            a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ) := by
        gcongr
        exact (show 0 ≤ a from (show 0 < a from ha).le)
      exact min_le_min hSqLe hi
    have hEventuallySmall :
        ∀ᶠ i : ℕ in atTop,
          min
              (a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
              (‖method.reducedGradient (i + 1)‖) < lowerBound := by
      rw [Metric.tendsto_atTop] at hMinTermTendstoZero
      rcases hMinTermTendstoZero lowerBound hLowerBoundPos with ⟨N, hN⟩
      refine Filter.eventually_atTop.2 ⟨N, fun i hi ↦ ?_⟩
      have hNonneg :
          0 ≤
            min
              (a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
              (‖method.reducedGradient (i + 1)‖) := by
        exact le_min
          (mul_nonneg (show 0 ≤ a from (show 0 < a from ha).le) (pow_nonneg (norm_nonneg _) _))
          (norm_nonneg _)
      simpa [Real.dist_eq, abs_of_nonneg hNonneg] using hN i hi
    have hEventuallyNotGe :
        ∀ᶠ i : ℕ in atTop,
          ¬ lowerBound ≤
            min
              (a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
              (‖method.reducedGradient (i + 1)‖) := by
      exact hEventuallySmall.mono fun i hi hge ↦ not_le.mpr hi hge
    exact hFreqLower hEventuallyNotGe
  exact hShiftedNorm

/-- For a nonterminating sufficient-decrease generalized reduced-gradient run with zero tolerance
and `0 < β < 1`, either the reduced-gradient norms tend to zero or the objective values tend to
minus infinity. The objective and constraint map are twice continuously differentiable. The
inverse basic Jacobian blocks and reciprocals of initial steplengths are uniformly bounded,
and sufficiently small trial-steplength times reduced-gradient norm ensures acceptance
uniformly over continuing stages. -/
theorem tendsto_reducedGradientNorm_zero_or_objective_tendsto_atBot
    (β : ℝ)
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hBoundedABInv :
      GeneralizedReducedGradientRun.uniformlyBoundedBasicJacobianInverse
        (GRGSufficientDecreaseMethod.toRun method))
    (hBoundedAlpha0Inv :
      ∃ C ∈ Set.Ici (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) → ‖(method.initialStepSize k)⁻¹‖ ≤ C)
    (hUniformAcceptanceThreshold : method.HasUniformAcceptanceThreshold)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hε : method.ε = 0)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k) :
    Tendsto (fun k : ℕ ↦ ‖method.reducedGradient k‖) atTop (nhds (0 : ℝ)) ∨
      Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot := by
  by_cases hObjective :
      Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot
  · -- The second alternative is exactly the `atBot` branch.
    exact Or.inr hObjective
  · rcases initialStepSize_ge_uniform_of_boundedInverseNorm method hBoundedAlpha0Inv with
      ⟨a, ha, hInitialLower⟩
    have hMixedDrop :=
      GRGSufficientDecreaseMethod.acceptedObjectiveDrop_ge_min_initialMulSq_or_norm
        method hUniformAcceptanceThreshold hβ
    rcases hMixedDrop with
      ⟨C, hCpos, hDropVar⟩
    have hDropFixed :
        ∃ C ∈ Set.Ioi (0 : ℝ),
          ∀ k, 1 ≤ k → method.active (k + 1) →
            C *
                min
                  (a * ‖method.reducedGradient k‖ ^ (2 : ℕ))
                  (‖method.reducedGradient k‖) ≤
              method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
      refine ⟨C, hCpos, ?_⟩
      intro k hk hnext
      -- Freeze the varying Step 3 steplength from the mixed estimate to the fixed lower bound
      -- provided by the reciprocal bound.
      have hMinMono :
          min
              (a * ‖method.reducedGradient k‖ ^ (2 : ℕ))
              (‖method.reducedGradient k‖) ≤
            min
              (method.initialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ))
              (‖method.reducedGradient k‖) := by
        apply min_le_min
        · exact mul_le_mul_of_nonneg_right
            (hInitialLower k hk hnext)
            (pow_nonneg (norm_nonneg _) _)
        · exact le_rfl
      have hScaled :
          C *
              min
                (a * ‖method.reducedGradient k‖ ^ (2 : ℕ))
                (‖method.reducedGradient k‖) ≤
            C *
              min
                (method.initialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ))
                (‖method.reducedGradient k‖) := by
        exact mul_le_mul_of_nonneg_left hMinMono (show 0 ≤ C from hCpos.le)
      exact le_trans hScaled (hDropVar k hk hnext)
    have hShifted :
        Tendsto (fun i : ℕ ↦ ‖method.reducedGradient (i + 1)‖) atTop (nhds (0 : ℝ)) :=
      tendsto_shiftedNorm_zero_of_mixedDrop
        method a ha hβ hε hNonterminating hObjective hDropFixed
    -- Remove the harmless one-step shift to recover the theorem's exact conclusion.
    exact Or.inl ((Filter.tendsto_add_atTop_iff_nat 1).mp hShifted)

end GRGSufficientDecreaseMethod
