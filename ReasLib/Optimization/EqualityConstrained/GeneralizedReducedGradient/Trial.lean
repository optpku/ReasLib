module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Generalized reduced-gradient trials

Dyadic backtracking halves the trial steplength. The nonbasic coordinates
move along the negative reduced gradient, while corrections in the basic
coordinates apply the inverse transpose of the basic Jacobian block to
the current constraint residual.

At a fixed steplength the finite search finds the first correction that
passes the residual test. Acceptance also requires that this correction
strictly decrease the objective from its value at the current iterate.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), as credited at the ReasBook project level.
-/

@[expose] public section

noncomputable section

variable {basicDim nonbasicDim : ℕ}

/-- Dyadic backtracking sends the initial steplength `αₖ⁽⁰⁾` to
`αₖ⁽⁰⁾ / 2ˡ` after `l` halvings. -/
def generalizedReducedGradientTrialStepSize (α0 : ℝ) (l : ℕ) : ℝ :=
  α0 / ((2 : ℝ) ^ l)

/-- The nonbasic trial update is
`x_N = (x_k)_N - α * g̃_k`. -/
def generalizedReducedGradientTrialNonbasic
    (xN gTilde : EuclideanSpace ℝ (Fin nonbasicDim)) (α : ℝ) : EuclideanSpace ℝ (Fin nonbasicDim) :=
  xN - α • gTilde

/-- The basic feasibility-restoration update is
`x_B = x_B - A_B⁻ᵀ c(x_B, x_N)`. -/
def generalizedReducedGradientCorrection
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (AB : Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (xB : EuclideanSpace ℝ (Fin basicDim))
    (xN : EuclideanSpace ℝ (Fin nonbasicDim)) : EuclideanSpace ℝ (Fin basicDim) :=
  xB - Matrix.toEuclideanLin (AB⁻¹).transpose (constraint (xB, xN))

/-- The trial point at outer stage `k`, backtracking count `l`, and correction count `j`
is `(x_B, x_N) = (trialBasic k l j, trialNonbasic k l)`. -/
def generalizedReducedGradientTrialPoint
    (trialBasic : ℕ → ℕ → ℕ → EuclideanSpace ℝ (Fin basicDim))
    (trialNonbasic : ℕ → ℕ → EuclideanSpace ℝ (Fin nonbasicDim))
    (k l j : ℕ) : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
  (trialBasic k l j, trialNonbasic k l)

/-- A correction passes the residual test when
`‖c(x_B, x_N)‖ ≤ ε̄`. -/
def generalizedReducedGradientResidualAccepts
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (εBar : ℝ)
    (trialBasic : ℕ → ℕ → ℕ → EuclideanSpace ℝ (Fin basicDim))
    (trialNonbasic : ℕ → ℕ → EuclideanSpace ℝ (Fin nonbasicDim))
    (k l j : ℕ) : Prop :=
  ‖constraint (generalizedReducedGradientTrialPoint trialBasic trialNonbasic k l j)‖ ≤ εBar

/-- The objective test requires the trial point to strictly decrease the objective value
relative to the current iterate `x_k`. -/
def generalizedReducedGradientObjectiveAccepts
    (objective : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (iterate : ℕ → (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)))
    (trialBasic : ℕ → ℕ → ℕ → EuclideanSpace ℝ (Fin basicDim))
    (trialNonbasic : ℕ → ℕ → EuclideanSpace ℝ (Fin nonbasicDim))
    (k l j : ℕ) : Prop :=
  objective (generalizedReducedGradientTrialPoint trialBasic trialNonbasic k l j) <
    objective (iterate k)

/-- An earlier backtracking trial is rejected either because no correction count passes the
residual test, or because the first residual-acceptable correction fails the objective-decrease
test. -/
inductive GeneralizedReducedGradientEarlierBacktrackRejection
    (objective : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (iterate : ℕ → (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)))
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (εBar : ℝ)
    (maxCorrections : ℕ)
    (trialBasic : ℕ → ℕ → ℕ → EuclideanSpace ℝ (Fin basicDim))
    (trialNonbasic : ℕ → ℕ → EuclideanSpace ℝ (Fin nonbasicDim))
    (k l : ℕ) : Prop where
  | noResidualAccepts
      (hnone : ∀ j, 1 ≤ j → j ≤ maxCorrections →
        ¬ generalizedReducedGradientResidualAccepts
            constraint
            εBar
            trialBasic
            trialNonbasic
            k
            l
            j) :
      GeneralizedReducedGradientEarlierBacktrackRejection
        objective
        iterate
        constraint
        εBar
        maxCorrections
        trialBasic
        trialNonbasic
        k
        l
  | firstResidualAcceptsFailsObjective
      (j : ℕ)
      (hj_lower : 1 ≤ j)
      (hj_upper : j ≤ maxCorrections)
      (hresidual :
        generalizedReducedGradientResidualAccepts
          constraint
          εBar
          trialBasic
          trialNonbasic
          k
          l
          j)
      (hfirst : ∀ i, 1 ≤ i → i < j →
        ¬ generalizedReducedGradientResidualAccepts
            constraint
            εBar
            trialBasic
            trialNonbasic
            k
            l
            i)
      (hobjective :
        ¬ generalizedReducedGradientObjectiveAccepts
            objective
            iterate
            trialBasic
            trialNonbasic
            k
            l
            j) :
      GeneralizedReducedGradientEarlierBacktrackRejection
        objective
        iterate
        constraint
        εBar
        maxCorrections
        trialBasic
        trialNonbasic
        k
        l

/-- The nonbasic trial attached to the current split point `x = (x_B, x_N)` and a
backtracking count `l` is
`x_N = x.2 - α_l • g̃(x)`, where `α_l = α⁽⁰⁾(x) / 2^l`. -/
def generalizedReducedGradientTrialNonbasicAt
    (reducedGradient : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
    (l : ℕ) : EuclideanSpace ℝ (Fin nonbasicDim) :=
  generalizedReducedGradientTrialNonbasic
    x.2
    (reducedGradient x)
    (generalizedReducedGradientTrialStepSize (initialStepSize x) l)

/-- The basic correction iteration attached to the current split point `x = (x_B, x_N)`
and backtracking count `l` starts from `x.1` and repeatedly applies
`x_B := x_B - A_B(x)⁻ᵀ c(x_B, x_N)`. -/
def generalizedReducedGradientTrialBasicAt
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (basicJacobian : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (reducedGradient : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
    (l : ℕ) : ℕ → EuclideanSpace ℝ (Fin basicDim)
  | 0 => x.1
  | j + 1 =>
      generalizedReducedGradientCorrection
        constraint
        (basicJacobian x)
        (generalizedReducedGradientTrialBasicAt
          constraint
          basicJacobian
          reducedGradient
          initialStepSize
          x
          l
          j)
        (generalizedReducedGradientTrialNonbasicAt reducedGradient initialStepSize x l)

/-- The split trial point attached to the current split point `x = (x_B, x_N)`, backtracking
count `l`, and correction count `j` is the pair formed from the `j`-th basic correction and the
nonbasic trial. -/
def generalizedReducedGradientTrialPointAt
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (basicJacobian : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (reducedGradient : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
    (l j : ℕ) : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
  ( generalizedReducedGradientTrialBasicAt
      constraint
      basicJacobian
      reducedGradient
      initialStepSize
      x
      l
      j
  , generalizedReducedGradientTrialNonbasicAt reducedGradient initialStepSize x l )

/-- The residual test at the current split point `x` accepts the correction count `j`
and backtracking count `l` exactly when the resulting trial point satisfies
`‖c(x_B, x_N)‖ ≤ ε̄`. -/
def generalizedReducedGradientResidualAcceptsAt
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (εBar : ℝ)
    (basicJacobian : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (reducedGradient : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) (l j : ℕ) : Prop :=
  ‖constraint
      (generalizedReducedGradientTrialPointAt
        constraint
        basicJacobian
        reducedGradient
        initialStepSize
        x
        l
        j)‖ ≤ εBar

/-- The objective test at the current split point `x` accepts the correction
count `j` and backtracking count `l` exactly when the resulting trial point strictly
decreases the objective value relative to `x`. -/
def generalizedReducedGradientObjectiveAcceptsAt
    (objective : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (basicJacobian : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (reducedGradient : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) (l j : ℕ) : Prop :=
  objective
      (generalizedReducedGradientTrialPointAt
        constraint
        basicJacobian
        reducedGradient
        initialStepSize
        x
        l
        j) <
    objective x

/-- The recursive residual search over the correction window `j, ..., j + remaining - 1` returns
the first correction count whose trial point satisfies the residual test, or `none` if no such
correction occurs in that window. -/
def generalizedReducedGradientFirstResidualAcceptedCorrectionAux
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (εBar : ℝ)
    (basicJacobian : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (reducedGradient : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
    (l : ℕ) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | j, remaining + 1 =>
      @ite (Option ℕ)
          (generalizedReducedGradientResidualAcceptsAt
            constraint
            εBar
            basicJacobian
            reducedGradient
            initialStepSize
            x
            l
            j)
        (Classical.propDecidable _)
        (some j)
        (generalizedReducedGradientFirstResidualAcceptedCorrectionAux
          constraint
          εBar
          basicJacobian
          reducedGradient
          initialStepSize
          x
          l
          (j + 1)
          remaining)

/-- The residual search attached to `x` and the backtracking count `l` inspects the positive
correction counts `1, ..., M` and returns the first one satisfying the residual test. -/
def generalizedReducedGradientFirstResidualAcceptedCorrection
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (εBar : ℝ)
    (basicJacobian : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (reducedGradient : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (maxCorrections : ℕ)
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) (l : ℕ) : Option ℕ :=
  generalizedReducedGradientFirstResidualAcceptedCorrectionAux
    constraint
    εBar
    basicJacobian
    reducedGradient
    initialStepSize
    x
    l
    1
    maxCorrections

/-- The accepted correction search attached to `x` and the backtracking count `l` returns the
first residual-acceptable correction when that first residual-acceptable correction also
passes the objective-decrease test; otherwise it returns `none`. -/
def generalizedReducedGradientAcceptedCorrectionAt
    (objective : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (basicJacobian : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (reducedGradient : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (εBar : ℝ) (maxCorrections : ℕ)
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) (l : ℕ) : Option ℕ :=
  match generalizedReducedGradientFirstResidualAcceptedCorrection
      constraint
      εBar
      basicJacobian
      reducedGradient
      initialStepSize
      maxCorrections
      x
      l with
  | some j =>
      @ite (Option ℕ)
          (generalizedReducedGradientObjectiveAcceptsAt
            objective
            constraint
            basicJacobian
            reducedGradient
            initialStepSize
            x
            l
            j)
        (Classical.propDecidable _)
        (some j)
        none
  | none => none

/-- A correction returned by the search over an arbitrary window satisfies the residual test. -/
theorem firstResidualAcceptedCorrectionAux_eq_some_implies_residualAcceptsAt
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (εBar : ℝ)
    (basicJacobian : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (reducedGradient : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
    (l : ℕ)
    {jStart remaining j : ℕ}
    (hfound :
      generalizedReducedGradientFirstResidualAcceptedCorrectionAux
          constraint
          εBar
          basicJacobian
          reducedGradient
          initialStepSize
          x
          l
          jStart
          remaining =
        some j) :
    generalizedReducedGradientResidualAcceptsAt
      constraint
      εBar
      basicJacobian
      reducedGradient
      initialStepSize
      x
      l
      j := by
  induction remaining generalizing jStart with
  | zero =>
      -- The empty Step 5 search window cannot return an accepted correction count.
      simp [generalizedReducedGradientFirstResidualAcceptedCorrectionAux] at hfound
  | succ remaining ih =>
      classical
      -- Inspect whether the current correction count already passes the residual test.
      by_cases hAccept :
          generalizedReducedGradientResidualAcceptsAt
            constraint
            εBar
            basicJacobian
            reducedGradient
            initialStepSize
            x
            l
            jStart
      · -- If it does, the auxiliary search returns the current correction count immediately.
        have hjStart : jStart = j := by
          simpa [generalizedReducedGradientFirstResidualAcceptedCorrectionAux, hAccept] using
            hfound
        simpa [hjStart] using hAccept
      · -- Otherwise the search recurses to the next correction count.
        have hnextFound :
            generalizedReducedGradientFirstResidualAcceptedCorrectionAux
                constraint
                εBar
                basicJacobian
                reducedGradient
                initialStepSize
                x
                l
                (jStart + 1)
                remaining =
              some j := by
          simpa [generalizedReducedGradientFirstResidualAcceptedCorrectionAux, hAccept] using
            hfound
        exact ih (jStart := jStart + 1) hnextFound

/-- A correction returned by the search starting at one satisfies the residual test. -/
theorem firstResidualAcceptedCorrection_eq_some_implies_residualAcceptsAt
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (εBar : ℝ)
    (basicJacobian : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (reducedGradient : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (maxCorrections : ℕ)
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) (l : ℕ) {j : ℕ}
    (hfound :
      generalizedReducedGradientFirstResidualAcceptedCorrection
          constraint
          εBar
          basicJacobian
          reducedGradient
          initialStepSize
          maxCorrections
          x
          l =
        some j) :
    generalizedReducedGradientResidualAcceptsAt
      constraint
      εBar
      basicJacobian
      reducedGradient
      initialStepSize
      x
      l
      j := by
  -- The public Step 5 search is the auxiliary search started at correction count `1`.
  simpa [generalizedReducedGradientFirstResidualAcceptedCorrection] using
    firstResidualAcceptedCorrectionAux_eq_some_implies_residualAcceptsAt
      (constraint := constraint)
      (εBar := εBar)
      (basicJacobian := basicJacobian)
      (reducedGradient := reducedGradient)
      (initialStepSize := initialStepSize)
      (x := x)
      (l := l)
      (jStart := 1)
      (remaining := maxCorrections)
      hfound

/-- A correction returned by the acceptance search satisfies both the residual bound
and the strict objective-decrease test. -/
theorem acceptedCorrectionAt_eq_some_implies_tests
    (objective : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (basicJacobian : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (reducedGradient : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (εBar : ℝ) (maxCorrections : ℕ)
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) (l : ℕ) {j : ℕ}
    (haccepted :
      generalizedReducedGradientAcceptedCorrectionAt
          objective
          constraint
          basicJacobian
          reducedGradient
          initialStepSize
          εBar
          maxCorrections
          x
          l =
        some j) :
    generalizedReducedGradientResidualAcceptsAt
        constraint
        εBar
        basicJacobian
        reducedGradient
        initialStepSize
        x
        l
        j ∧
      generalizedReducedGradientObjectiveAcceptsAt
        objective
        constraint
        basicJacobian
        reducedGradient
        initialStepSize
        x
        l
        j := by
  classical
  -- Inspect the first residual-acceptable correction returned by the Step 5 search.
  cases
      hFirst :
        generalizedReducedGradientFirstResidualAcceptedCorrection
          constraint
          εBar
          basicJacobian
          reducedGradient
          initialStepSize
          maxCorrections
          x
          l
    with
  | none =>
      simp [generalizedReducedGradientAcceptedCorrectionAt, hFirst] at haccepted
  | some j0 =>
      -- The accepted search succeeds exactly when the Step 7 objective test also succeeds.
      by_cases hObjective :
          generalizedReducedGradientObjectiveAcceptsAt
            objective
            constraint
            basicJacobian
            reducedGradient
            initialStepSize
            x
            l
            j0
      · have hAcceptedValue :
            (if generalizedReducedGradientObjectiveAcceptsAt
                  objective
                  constraint
                  basicJacobian
                  reducedGradient
                  initialStepSize
                  x
                  l
                  j0 then
                some j0
              else
                none) =
              some j := by
          simpa [generalizedReducedGradientAcceptedCorrectionAt, hFirst] using haccepted
        have hj0some : some j0 = some j := by
          simpa [hObjective] using hAcceptedValue
        have hj0 : j0 = j := by
          injection hj0some
        subst j
        exact ⟨
          firstResidualAcceptedCorrection_eq_some_implies_residualAcceptsAt
            (constraint := constraint)
            (εBar := εBar)
            (basicJacobian := basicJacobian)
            (reducedGradient := reducedGradient)
            (initialStepSize := initialStepSize)
            (maxCorrections := maxCorrections)
            (x := x)
            (l := l)
            hFirst,
          hObjective⟩
      · have : False := by
          have hAcceptedValue :
              (if generalizedReducedGradientObjectiveAcceptsAt
                    objective
                    constraint
                    basicJacobian
                    reducedGradient
                    initialStepSize
                    x
                    l
                    j0 then
                  some j0
                else
                  none) =
                some j := by
            simpa [generalizedReducedGradientAcceptedCorrectionAt, hFirst] using haccepted
          simp [hObjective] at hAcceptedValue
        exact this.elim

/-- The nonbasic trial attached to stage `k` and backtracking count `l` uses the stage
data `x_k`, `g̃_k`, and `α_k⁽⁰⁾`. -/
def generalizedReducedGradientStageTrialNonbasic
    (iterate : ℕ → (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)))
    (reducedGradient : ℕ → EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : ℕ → ℝ)
    (k l : ℕ) : EuclideanSpace ℝ (Fin nonbasicDim) :=
  generalizedReducedGradientTrialNonbasic
    (iterate k).2
    (reducedGradient k)
    (generalizedReducedGradientTrialStepSize (initialStepSize k) l)

/-- The basic correction iteration attached to stage `k` and backtracking count `l`
starts from `(x_k)_B` and uses the stage data `A_B`, `g̃_k`, and `α_k⁽⁰⁾`. -/
def generalizedReducedGradientStageTrialBasic
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (basicJacobian : ℕ → Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (reducedGradient : ℕ → EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : ℕ → ℝ)
    (iterate : ℕ → (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)))
    (k l : ℕ) : ℕ → EuclideanSpace ℝ (Fin basicDim) :=
  generalizedReducedGradientTrialBasicAt
    constraint
    (fun _ ↦ basicJacobian k)
    (fun _ ↦ reducedGradient k)
    (fun _ ↦ initialStepSize k)
    (iterate k)
    l

/-- The split trial point attached to stage `k`, backtracking count `l`, and correction
count `j` is the pair formed from the `j`-th basic correction and the nonbasic
trial at stage `k`. -/
def generalizedReducedGradientStageTrialPoint
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (basicJacobian : ℕ → Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (reducedGradient : ℕ → EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : ℕ → ℝ)
    (iterate : ℕ → (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)))
    (k l j : ℕ) : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
  generalizedReducedGradientTrialPoint
    (generalizedReducedGradientStageTrialBasic
      constraint
      basicJacobian
      reducedGradient
      initialStepSize
      iterate)
    (generalizedReducedGradientStageTrialNonbasic
      iterate
      reducedGradient
      initialStepSize)
    k
    l
    j

/-- The residual search at stage `k` and backtracking count `l` returns the first residual-
acceptable correction count among `1, ..., M`, if one exists. -/
def generalizedReducedGradientStageFirstResidualAcceptedCorrection
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (εBar : ℝ)
    (basicJacobian : ℕ → Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (reducedGradient : ℕ → EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : ℕ → ℝ)
    (maxCorrections : ℕ)
    (iterate : ℕ → (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)))
    (k l : ℕ) : Option ℕ :=
  generalizedReducedGradientFirstResidualAcceptedCorrection
    constraint
    εBar
    (fun _ ↦ basicJacobian k)
    (fun _ ↦ reducedGradient k)
    (fun _ ↦ initialStepSize k)
    maxCorrections
    (iterate k)
    l

/-- The acceptance search at stage `k` and backtracking count `l` returns the first
residual-acceptable correction count when that first residual-acceptable correction also
decreases the objective; otherwise it returns `none`. -/
def generalizedReducedGradientStageAcceptedCorrectionAt
    (objective : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (constraint : (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
      EuclideanSpace ℝ (Fin basicDim))
    (basicJacobian : ℕ → Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (reducedGradient : ℕ → EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : ℕ → ℝ)
    (εBar : ℝ) (maxCorrections : ℕ)
    (iterate : ℕ → (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)))
    (k l : ℕ) : Option ℕ :=
  generalizedReducedGradientAcceptedCorrectionAt
    objective
    constraint
    (fun _ ↦ basicJacobian k)
    (fun _ ↦ reducedGradient k)
    (fun _ ↦ initialStepSize k)
    εBar
    maxCorrections
    (iterate k)
    l
