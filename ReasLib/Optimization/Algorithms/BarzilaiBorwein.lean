/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration
public import ReasLib.Optimization.LineSearch.Backtracking
public import ReasLib.Optimization.LineSearch.NonmonotoneArmijo

/-!
# Barzilai–Borwein gradient method

A safeguarded spectral parameter determines the initial trial step by
reciprocation. The nonmonotone Armijo test compares trial objective
values with the maximum over a window of recent iterates, and the
recorded backtracking search selects the first acceptable trial.

At nonterminal iterations the accepted step length is positive, the
iterate follows the steepest-descent update, and the next spectral
parameter is given by a quotient involving the gradient difference.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 3.
-/

@[expose] public section

universe u

namespace BarzilaiBorwein

noncomputable section

/-- Input data and scalar bounds for the Barzilai-Borwein gradient algorithm, including the
lower and upper spectral cutoffs. -/
structure Params (E : Type u) where
  x0 : E
  ε : ℝ
  M : ℕ
  ρ : ℝ
  δ : ℝ
  σ₁ : ℝ
  σ₂ : ℝ
  αLower : ℝ
  αUpper : ℝ
  epsilon_pos : 0 < ε
  rho_mem : ρ ∈ Set.Ioo (0 : ℝ) 1
  delta_pos : 0 < δ
  sigma_bounds : 0 < σ₁ ∧ σ₁ < σ₂ ∧ σ₂ < 1
  alpha_bounds : 0 < αLower ∧ αLower < αUpper

variable {E : Type u}

/-- Keep the spectral parameter `αk` inside the closed cutoff interval and reset it to
`params.δ` outside that interval. -/
def Params.trialAlpha (params : Params E)
    (αk : ℝ) : ℝ :=
  if αk ∈ Set.Icc params.αLower params.αUpper then αk else params.δ

/-- The initial trial step length is the reciprocal of the safeguarded spectral parameter. -/
def Params.trialStep (params : Params E)
    (αk : ℝ) : ℝ :=
  1 / Params.trialAlpha params αk

/-- The cutoff and reset rule gives a positive spectral parameter. -/
theorem Params.trialAlpha_pos (params : Params E)
    (αk : ℝ) : 0 < Params.trialAlpha params αk := by
  by_cases hα : αk ∈ Set.Icc params.αLower params.αUpper
  · have hPos : 0 < αk := lt_of_lt_of_le params.alpha_bounds.1 hα.1
    simpa [Params.trialAlpha, hα] using hPos
  · simpa [Params.trialAlpha, hα] using params.delta_pos

/-- The reciprocal trial step length is positive. -/
theorem Params.trialStep_pos (params : Params E)
    (αk : ℝ) : 0 < Params.trialStep params αk := by
  simpa [Params.trialStep] using
    one_div_pos.mpr (Params.trialAlpha_pos params αk)

/-- The accepted backtracking scale is the schedule value at the length of the shrink trace. -/
def acceptedScale (σ₁ : ℝ) (shrinkFactors : ℕ → List ℝ) (k : ℕ) : ℝ :=
  backtrackingArmijoStepSizes σ₁ (shrinkFactors k) (shrinkFactors k).length

/-- The accepted step length is the backtracking scale times the initial trial step. -/
def Params.stepSize (params : Params E)
    (α : ℕ → ℝ) (shrinkFactors : ℕ → List ℝ) (k : ℕ) : ℝ :=
  BarzilaiBorwein.acceptedScale params.σ₁ shrinkFactors k * Params.trialStep params (α k)

section

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The nonmonotone Armijo inequality for a steepest-descent update compares its objective
value with the bounded recent maximum minus the required decrease. -/
def Params.accepts (params : Params E)
    (f : E → ℝ) (x : ℕ → E) (k : ℕ) (stepSize : ℝ) : Prop :=
  f (GradientDescent.update f stepSize (x k)) ≤
    nonmonotoneArmijoReferenceValue f x k params.M -
      params.ρ * stepSize * ‖gradient f (x k)‖ ^ 2

/-- The nonmonotone acceptance test at a supplied trial point uses the initial trial step
multiplied by the supplied scale in the required decrease. -/
def Params.acceptable (params : Params E)
    (f : E → ℝ) (x : ℕ → E) (k : ℕ) (αk : ℝ) : ℝ → E → Prop :=
  fun scale z ↦
    f z ≤
      nonmonotoneArmijoReferenceValue f x k params.M -
        params.ρ * (scale * Params.trialStep params αk) * ‖gradient f (x k)‖ ^ 2

/-- Evaluating the canonical acceptability predicate at the corresponding scaled steepest-descent
trial point gives the acceptance inequality for the resulting step length. -/
theorem Params.acceptable_iff_accepts
    (params : Params E) (f : E → ℝ) (x : ℕ → E) (k : ℕ) (αk scale : ℝ) :
    Params.acceptable params f x k αk scale
        (GradientDescent.update f (scale * Params.trialStep params αk) (x k)) ↔
      Params.accepts params f x k (scale * Params.trialStep params αk) := by
  rfl

/-- The forward gradient difference is the increment `g_{k+1} - g_k`. -/
def gradientDifference (g : ℕ → E) (k : ℕ) : E :=
  g (k + 1) - g k

/-- A Barzilai-Borwein gradient run with nonmonotone backtracking on a real Hilbert space.

The run records iterates `x`, gradients `g`, spectral parameters `α`, and backtracking
shrink-factor traces. It starts at the prescribed point and records a gradient of the
objective at every iterate. Whenever the gradient norm exceeds the tolerance, the
safeguarded spectral parameter supplies the reciprocal trial step. The shrink factors lie
in the prescribed interval, and the end of the trace is the first trial passing the
nonmonotone acceptance test. The accepted step scales the trial step by the recorded
backtracking factor and is positive. The next iterate takes this steepest-descent step, and
the next spectral parameter is given by the signed quotient using the forward gradient
difference `g (k + 1) - g k`. -/
structure Run (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] where
  params : Params E
  f : E → ℝ
  x : ℕ → E
  g : ℕ → E
  α : ℕ → ℝ
  shrinkFactors : ℕ → List ℝ
  start : x 0 = params.x0
  hasGradientAt (k : ℕ) : HasGradientAt f (g k) (x k)
  shrinkFactors_mem (k : ℕ) (hk : params.ε < ‖g k‖) (σ : ℝ) (hσ : σ ∈ shrinkFactors k) :
      params.σ₁ ≤ σ ∧ σ ≤ params.σ₂
  lineSearch (k : ℕ) (hk : params.ε < ‖g k‖) :
      IsBacktrackingLineSearchStep
        (Params.acceptable params f x k (α k))
        (x k)
        ((Params.trialStep params (α k)) • GradientDescent.direction f (x k))
        (backtrackingArmijoStepSizes params.σ₁ (shrinkFactors k))
        (shrinkFactors k).length
  nextPoint_eq (k : ℕ) (hk : params.ε < ‖g k‖) :
      x (k + 1) =
        GradientDescent.update f (Params.stepSize params α shrinkFactors k) (x k)
  nextAlpha_eq (k : ℕ) (hk : params.ε < ‖g k‖) :
      α (k + 1) =
        -(inner ℝ (g k) (gradientDifference g k)) /
          (Params.stepSize params α shrinkFactors k * inner ℝ (g k) (g k))

namespace Run

/-- The iterate sequence `k ↦ x_k` recorded by a Barzilai-Borwein run. -/
def iterates (run : Run E) : ℕ → E :=
  run.x

/-- The accepted backtracking scale at iteration `k`. -/
def acceptedScale (run : Run E) (k : ℕ) : ℝ :=
  BarzilaiBorwein.acceptedScale run.params.σ₁ run.shrinkFactors k

/-- The accepted step length `λ_k` determined by the recorded backtracking trace. -/
def stepSize (run : Run E) (k : ℕ) : ℝ :=
  Params.stepSize run.params run.α run.shrinkFactors k

/-- The forward gradient difference `y_k = g_{k+1} - g_k`. -/
def y (run : Run E) (k : ℕ) : E :=
  gradientDifference run.g k

/-- Evaluating the iterate map at `k` gives the recorded iterate `x_k`. -/
theorem iterates_apply (run : Run E) (k : ℕ) :
    run.iterates k = run.x k := rfl

/-- Unfolding `acceptedScale` recovers the schedule value at the length of the shrink trace. -/
theorem acceptedScale_eq (run : Run E) (k : ℕ) :
    run.acceptedScale k =
      backtrackingArmijoStepSizes run.params.σ₁ (run.shrinkFactors k)
        (run.shrinkFactors k).length :=
  rfl

/-- Unfolding `stepSize` recovers the accepted backtracking scale times the initial trial step. -/
theorem stepSize_eq (run : Run E) (k : ℕ) :
    run.stepSize k =
      backtrackingArmijoStepSizes run.params.σ₁ (run.shrinkFactors k) (run.shrinkFactors k).length *
        Params.trialStep run.params (run.α k) :=
  rfl

/-- Unfolding `y` recovers the forward gradient difference `g_{k+1} - g_k`. -/
theorem y_eq (run : Run E) (k : ℕ) :
    run.y k = run.g (k + 1) - run.g k :=
  rfl

/-- The explicit gradient data in a Barzilai-Borwein run agree with the canonical gradient. -/
theorem gradient_eq (run : Run E) (k : ℕ) :
    gradient run.f (run.x k) = run.g k :=
  (run.hasGradientAt k).gradient

/-- A nonterminal iteration of a Barzilai-Borwein run carries the least-acceptance
backtracking witness on the steepest-descent direction scaled by the initial trial step. -/
theorem lineSearch_of_not_stopped
    (run : Run E) {k : ℕ} (hk : run.params.ε < ‖run.g k‖) :
    IsBacktrackingLineSearchStep
      (Params.acceptable run.params run.f run.x k (run.α k))
      (run.x k)
      ((Params.trialStep run.params (run.α k)) •
        GradientDescent.direction run.f (run.x k))
      (backtrackingArmijoStepSizes run.params.σ₁ (run.shrinkFactors k))
      (run.shrinkFactors k).length :=
  run.lineSearch k hk

/-- A nonterminal iteration satisfies the nonmonotone acceptance test at its accepted
step length. -/
theorem accepts_of_not_stopped
    (run : Run E) {k : ℕ} (hk : run.params.ε < ‖run.g k‖) :
    Params.accepts run.params run.f run.x k (run.stepSize k) := by
  have hAcceptable :
      Params.acceptable run.params run.f run.x k (run.α k)
        (run.acceptedScale k)
        (GradientDescent.update run.f (run.stepSize k) (run.x k)) := by
    simpa [Run.acceptedScale, BarzilaiBorwein.acceptedScale,
      run.stepSize_eq k, backtrackingTrialPoint_apply, GradientDescent.update_apply, smul_smul] using
      (run.lineSearch_of_not_stopped hk).accepts
  simpa [Run.acceptedScale, BarzilaiBorwein.acceptedScale,
    run.stepSize_eq k] using
    (Params.acceptable_iff_accepts run.params run.f run.x k (run.α k)
      (run.acceptedScale k)).mp hAcceptable

/-- A nonterminal iteration of a Barzilai-Borwein run uses a positive accepted step `λ_k`. -/
theorem stepSize_pos_of_not_stopped
    (run : Run E) {k : ℕ} (hk : run.params.ε < ‖run.g k‖) :
    0 < run.stepSize k := by
  rw [run.stepSize_eq k]
  exact mul_pos
    (run.lineSearch_of_not_stopped hk).acceptedStep_pos
    (Params.trialStep_pos run.params (run.α k))

/-- At a nonterminal iteration, every trial before the accepted index fails the
nonmonotone acceptance test. -/
theorem not_accepts_of_lt
    (run : Run E) {k : ℕ} (hk : run.params.ε < ‖run.g k‖)
    {m : ℕ} (hm : m < (run.shrinkFactors k).length) :
    ¬ Params.accepts run.params run.f run.x k
      (backtrackingArmijoStepSizes run.params.σ₁ (run.shrinkFactors k) m *
        Params.trialStep run.params (run.α k)) := by
  intro hAccepts
  apply (run.lineSearch_of_not_stopped hk).not_accepts_of_lt hm
  have hAcceptable :
      Params.acceptable run.params run.f run.x k (run.α k)
        (backtrackingArmijoStepSizes run.params.σ₁ (run.shrinkFactors k) m)
        (GradientDescent.update run.f
          (backtrackingArmijoStepSizes run.params.σ₁ (run.shrinkFactors k) m *
            Params.trialStep run.params (run.α k)) (run.x k)) :=
    (Params.acceptable_iff_accepts run.params run.f run.x k (run.α k)
      (backtrackingArmijoStepSizes run.params.σ₁ (run.shrinkFactors k) m)).mpr hAccepts
  simpa [backtrackingTrialPoint_apply, GradientDescent.update_apply, smul_smul] using hAcceptable

/-- The next iterate at a nonterminal step is the steepest-descent update with the
accepted step length `λ_k`. -/
theorem nextPoint_eq_of_not_stopped
    (run : Run E) {k : ℕ} (hk : run.params.ε < ‖run.g k‖) :
    run.x (k + 1) = GradientDescent.update run.f (run.stepSize k) (run.x k) := by
  simpa [Run.stepSize, Params.stepSize] using
    run.nextPoint_eq k hk

/-- At a nonterminal iteration, the next point is `x_{k+1} = x_k - λ_k g_k`, using the
accepted step length and the recorded gradient. -/
theorem nextPoint_eq_sub_of_not_stopped
    (run : Run E) {k : ℕ} (hk : run.params.ε < ‖run.g k‖) :
    run.x (k + 1) = run.x k - (run.stepSize k) • run.g k := by
  simpa [GradientDescent.update_eq_sub_smul_gradient, run.gradient_eq k] using
    run.nextPoint_eq_of_not_stopped hk

/-- On every nonterminal iteration, the spectral quotient denominator is strictly positive. -/
theorem nextAlpha_denom_pos_of_not_stopped
    (run : Run E) {k : ℕ} (hk : run.params.ε < ‖run.g k‖) :
    0 < run.stepSize k * inner ℝ (run.g k) (run.g k) := by
  refine mul_pos (run.stepSize_pos_of_not_stopped hk) ?_
  have hg_norm_pos : 0 < ‖run.g k‖ := lt_trans run.params.epsilon_pos hk
  simpa only [real_inner_self_eq_norm_sq] using pow_pos hg_norm_pos 2

/-- At a nonterminal iteration, the next spectral parameter is the negative inner product of
the current gradient and forward gradient difference divided by the accepted step times
the squared gradient norm. -/
theorem nextAlpha_eq_of_not_stopped
    (run : Run E) {k : ℕ} (hk : run.params.ε < ‖run.g k‖) :
    run.α (k + 1) = -(inner ℝ (run.g k) (run.y k)) /
      (run.stepSize k * inner ℝ (run.g k) (run.g k)) := by
  simpa [Run.y, Run.stepSize,
    gradientDifference, Params.stepSize] using
    run.nextAlpha_eq k hk

end Run

end

end

end BarzilaiBorwein
