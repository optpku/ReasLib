/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.ContDiff
public import ReasLib.Analysis.Calculus.Gradient.CriticalPoint
public import ReasLib.Optimization.Algorithms.GradientDescent.ExactSequence
import Mathlib.Tactic.Linarith
import ReasLib.Optimization.LineSearch.DescentDirection

/-!
# Critical subsequential limits of exact steepest descent

Every subsequential limit of exact steepest descent for a continuously
differentiable objective on a real Hilbert space is critical. A nonzero
gradient at a putative limit would give a fixed positive trial step
with uniform objective decrease nearby. Exact line search achieves
at least that decrease, which contradicts convergence of the objective
values along the subsequence.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 3.
-/

public section

open Filter

namespace GradientDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a continuously differentiable objective and fixed trial step `τ`, the change in
objective value after the steepest-descent update depends continuously on the base point. -/
private lemma continuous_steepestDescent_trial_gap
    (f : E → ℝ)
    (hC1 : ContDiff ℝ 1 f)
    (τ : ℝ) :
    Continuous (fun y : E ↦ f (update f τ y) - f y) := by
  have hGrad : Continuous (gradient f) :=
    continuous_iff_continuousAt.mpr (fun _ ↦ hC1.contDiffAt.continuousAt_gradient one_ne_zero)
  have hStep : Continuous (fun y : E ↦ update f τ y) := by
    have hAffine : Continuous (fun y : E ↦ y + τ • (-gradient f y)) :=
      continuous_id.add ((hGrad.neg).const_smul τ)
    simpa only [update_apply, direction] using hAffine
  exact (hC1.continuous.comp hStep).sub hC1.continuous

/-- If a continuously differentiable objective has nonzero gradient at `xStar`, one fixed
positive steepest-descent trial step yields a uniform objective decrease near `xStar`. -/
private lemma eventually_trial_step_decrease_of_gradient_ne_zero
    (f : E → ℝ)
    (hC1 : ContDiff ℝ 1 f)
    {xStar : E}
    (hGradNe : gradient f xStar ≠ 0) :
    ∃ τ > 0, ∃ η > 0, ∀ᶠ y in nhds xStar, f (update f τ y) ≤ f y - η := by
  -- A nonzero gradient makes the steepest-descent direction a genuine descent direction.
  have hDescent :
      IsDescentDirectionAt f xStar (direction f xStar) :=
    isDescentDirectionAt_neg_gradient_of_gradient_ne f xStar hGradNe
  obtain ⟨δ, hδpos, hLocalDecrease⟩ := hDescent.exists_localDecrease_lineSearchObjective
  let τ : ℝ := δ / 2
  have hτpos : 0 < τ := by
    dsimp [τ]
    linarith
  have hτlt : τ < δ := by
    dsimp [τ]
    linarith
  have hDecreaseAt :
      f (update f τ xStar) < f xStar := by
    -- Choosing a small positive step on the steepest-descent ray strictly lowers `f` at `xStar`.
    have hProfileDecrease := hLocalDecrease τ hτpos hτlt
    rw [LineSearch.profile_zero] at hProfileDecrease
    simpa only [LineSearch.profile_apply, update_apply] using hProfileDecrease
  let g : E → ℝ := fun y ↦ f (update f τ y) - f y
  have hgCont : Continuous g := by
    simpa [g] using continuous_steepestDescent_trial_gap f hC1 τ
  have hgNeg : g xStar < 0 := by
    -- The chosen trial step has strictly negative objective gap at the limit point.
    dsimp [g]
    linarith
  let η : ℝ := -g xStar / 2
  have hηpos : 0 < η := by
    dsimp [η]
    linarith
  have hGapEventually : ∀ᶠ y in nhds xStar, g y < -η := by
    -- Continuity preserves a strict negative margin on a neighborhood of `xStar`.
    have hConst : ContinuousAt (fun _ : E ↦ (-η : ℝ)) xStar := continuous_const.continuousAt
    have hPoint : g xStar < (-η : ℝ) := by
      dsimp [η]
      linarith
    exact hgCont.continuousAt.eventually_lt hConst hPoint
  refine ⟨τ, hτpos, η, hηpos, ?_⟩
  refine hGapEventually.mono ?_
  intro y hy
  -- Re-expressing the strict gap gives the claimed uniform decrease inequality.
  dsimp [g] at hy ⊢
  linarith

/-- Every limit `xStar` of a subsequence of an exact steepest-descent sequence for a
continuously differentiable real-valued objective on a real Hilbert space is a critical point. -/
theorem isCriticalPoint_of_exactSequence_tendsto_subseq
    (f : E → ℝ)
    (x : ℕ → E)
    (α : ℕ → ℝ)
    (hC1 : ContDiff ℝ 1 f)
    (hSeq : IsExactSequence f x α)
    {xStar : E}
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hTendsto : Tendsto (x ∘ φ) atTop (nhds xStar)) :
    ReasLib.IsCriticalPoint ℝ f xStar := by
  rw [ReasLib.isCriticalPoint_iff_gradient_eq_zero]
  refine ⟨?_, ?_⟩
  · -- A nonstationary accumulation point would force a fixed objective decrease along the
    -- convergent subsequence, contradicting convergence of the objective values.
    by_contra hGradNe
    obtain ⟨τ, hτpos, η, hηpos, hTrialDecrease⟩ :=
      eventually_trial_step_decrease_of_gradient_ne_zero f hC1 hGradNe
    have hAntitone : Antitone (fun k : ℕ ↦ f (x k)) :=
      hSeq.objective_antitone
    have hAlongSubseq :
        ∀ᶠ k in atTop, f (update f τ (x (φ k))) ≤ f (x (φ k)) - η := by
      -- The neighborhood decrease transfers to the convergent subsequence.
      simpa [Function.comp_def] using hTendsto.eventually hTrialDecrease
    have hSubseqDecrease :
        ∀ᶠ k in atTop, f (x (φ (k + 1))) ≤ f (x (φ k)) - η := by
      refine hAlongSubseq.mono ?_
      intro k hk
      have hExactChoice :
          f (x (φ k + 1)) ≤ f (update f τ (x (φ k))) := by
        -- Exact line search does no worse than the fixed admissible trial step `τ`.
        have hOpt := (hSeq.exactLineSearch (φ k)).optimal (α := τ) (le_of_lt hτpos)
        rw [hSeq.update (φ k)]
        simpa only [LineSearch.profile_apply, update_apply] using hOpt
      have hFuture :
          f (x (φ (k + 1))) ≤ f (x (φ k + 1)) := by
        -- The whole objective sequence is nonincreasing, so later subsequence terms are no larger.
        exact hAntitone (Nat.succ_le_of_lt (hφ (Nat.lt_succ_self k)))
      exact hFuture.trans (hExactChoice.trans hk)
    have hValueTendsto :
        Tendsto (fun k ↦ f (x (φ k))) atTop (nhds (f xStar)) := by
      -- Continuity of `f` sends the convergent subsequence to convergent objective values.
      exact hC1.continuous.continuousAt.tendsto.comp hTendsto
    have hValueTendstoTail :
        Tendsto (fun k ↦ f (x (φ (k + 1)))) atTop (nhds (f xStar)) := by
      -- Shifting the subsequence by one index preserves the same limit.
      exact (tendsto_add_atTop_iff_nat 1).2 hValueTendsto
    have hRightTendsto :
        Tendsto (fun k ↦ f (x (φ k)) - η) atTop (nhds (f xStar - η)) := by
      -- Subtracting the fixed positive margin shifts the limiting objective value by `η`.
      exact hValueTendsto.sub tendsto_const_nhds
    have hStrictEventually :
        ∀ᶠ k in atTop, f (x (φ k)) - η < f (x (φ (k + 1))) := by
      -- The shifted right-hand side converges strictly below the unshifted left-hand side.
      have hSep : f xStar - η < f xStar := by
        linarith
      exact hRightTendsto.eventually_lt hValueTendstoTail hSep
    have hContradiction : ∀ᶠ k in (atTop : Filter ℕ), False := by
      filter_upwards [hStrictEventually, hSubseqDecrease] with k hkStrict hkLe
      exact not_lt_of_ge hkLe hkStrict
    rcases hContradiction.exists_forall_of_atTop with ⟨k0, hk0⟩
    exact hk0 k0 le_rfl
  · -- `C¹` regularity gives differentiability at the accumulation point.
    exact hC1.contDiffAt.differentiableAt_one

end GradientDescent
