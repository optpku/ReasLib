module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import ReasLib.Optimization.EqualityConstrained.GeneralizedReducedGradient.Trial
public import ReasLib.Optimization.EqualityConstrained.GeneralizedReducedGradient.Run
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sufficient decrease for generalized reduced-gradient runs

The dyadic backtracking search checks the first correction that meets the
residual tolerance at each trial step. It accepts the corrected point if
the objective falls by at least `β α ‖g̃‖² / 2`, where `α` is the trial step
size and `g̃` is the reduced gradient. A uniform bound on backtracking depth
and a positive lower bound on initial step sizes give a quadratic
objective-drop bound. A uniform acceptance threshold also yields a
lower bound that is the minimum of a quadratic and a linear term in the
reduced-gradient norm.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming* (2006), Chapter 11.
-/

@[expose] public section

noncomputable section

variable {basicDim nonbasicDim : ℕ}

/-- A trial point passes the sufficient-decrease test when its objective is at most the current
objective minus half the product of the trial steplength, β, and the squared reduced-gradient norm. -/
def generalizedReducedGradientSufficientDecreaseAccepts
    (objective :
      (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (iterate : ℕ → (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)))
    (trialBasic : ℕ → ℕ → ℕ → EuclideanSpace ℝ (Fin basicDim))
    (trialNonbasic : ℕ → ℕ → EuclideanSpace ℝ (Fin nonbasicDim))
    (reducedGradient : ℕ → EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : ℕ → ℝ)
    (β : ℝ)
    (k l j : ℕ) : Prop :=
  objective (generalizedReducedGradientTrialPoint trialBasic trialNonbasic k l j) ≤
    objective (iterate k) -
      (generalizedReducedGradientTrialStepSize (initialStepSize k) l * β *
        ‖reducedGradient k‖ ^ (2 : ℕ)) / 2

/-- At stage `k` and backtracking depth `l`, return the first residual-acceptable correction
if its trial point passes the sufficient-decrease test. Return `none` if the residual search
finds no correction or if that first correction fails the test. -/
def generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
    (objective :
      (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) → ℝ)
    (constraint :
      (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) →
        EuclideanSpace ℝ (Fin basicDim))
    (basicJacobian : ℕ → Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (reducedGradient : ℕ → EuclideanSpace ℝ (Fin nonbasicDim))
    (initialStepSize : ℕ → ℝ)
    (β εBar : ℝ) (maxCorrections : ℕ)
    (iterate : ℕ → (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)))
    (k l : ℕ) : Option ℕ := by
  classical
  exact
    match generalizedReducedGradientStageFirstResidualAcceptedCorrection
        constraint
        εBar
        basicJacobian
        reducedGradient
        initialStepSize
        maxCorrections
        iterate
        k
        l with
    | some j =>
        if generalizedReducedGradientSufficientDecreaseAccepts
            objective
            iterate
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
            reducedGradient
            initialStepSize
            β
            k
            l
            j then
          some j
        else
          none
    | none => none

/-- A generalized reduced-gradient run with dyadic backtracking and a sufficient-decrease search.
It records the first accepted backtracking depth, its residual correction, and the resulting
successor iterate. Initial steplengths are positive at continuing positive stages, and the
iterates satisfy the equality constraints at active positive stages. -/
structure GRGSufficientDecreaseMethod
    (β : ℝ) extends _root_.GeneralizedReducedGradientRun (basicDim := basicDim) (nonbasicDim := nonbasicDim) where
  εBar : ℝ
  maxCorrections : ℕ
  acceptedBacktrack : ℕ → ℕ
  acceptedCorrection : ℕ → ℕ
  epsilonBar_pos : 0 < εBar
  maxCorrections_pos : 0 < maxCorrections
  initialStepSize_pos :
    ∀ k, 1 ≤ k → active (k + 1) → 0 < initialStepSize k
  constraint_iterate_eq_zero_of_active :
    ∀ k, 1 ≤ k → active k → constraint (iterate k) = 0
  earlierBacktrackingRejected :
    ∀ k, 1 ≤ k → active (k + 1) →
      ∀ l, l < acceptedBacktrack k →
        generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
            objective
            constraint
            basicJacobian
            reducedGradient
            initialStepSize
            β
            εBar
            maxCorrections
            iterate
            k
            l =
          none
  acceptedCorrectionAt_eq_some :
    ∀ k, 1 ≤ k → active (k + 1) →
      generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
          objective
          constraint
          basicJacobian
          reducedGradient
          initialStepSize
          β
          εBar
          maxCorrections
          iterate
          k
          (acceptedBacktrack k) =
        some (acceptedCorrection k)
  iterate_succ_eq_acceptedTrialPoint :
    ∀ k, 1 ≤ k → active (k + 1) →
      iterate (k + 1) =
        generalizedReducedGradientStageTrialPoint
          constraint
          basicJacobian
          reducedGradient
          initialStepSize
          iterate
          k
          (acceptedBacktrack k)
          (acceptedCorrection k)

namespace GRGSufficientDecreaseMethod

variable {β : ℝ}

/-- Forget the backtracking counters and retain only the underlying generalized
reduced-gradient run. -/
abbrev toRun
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β) :
    _root_.GeneralizedReducedGradientRun (basicDim := basicDim) (nonbasicDim := nonbasicDim) :=
  method.toGeneralizedReducedGradientRun

/-- The accepted steplength at a continuing stage is the initial steplength `α_k⁽⁰⁾`
after the recorded number of halvings. -/
def acceptedTrialStepSize
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (k : ℕ) : ℝ :=
  generalizedReducedGradientTrialStepSize
    (method.initialStepSize k)
    (method.acceptedBacktrack k)

/-- The accepted residual-corrected trial point at a continuing stage is the point determined by the
accepted backtracking count and the accepted correction count returned by the sufficient-decrease search. -/
def acceptedTrialPoint
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (k : ℕ) : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
  generalizedReducedGradientStageTrialPoint
    method.constraint
    method.basicJacobian
    method.reducedGradient
    method.initialStepSize
    method.iterate
    k
    (method.acceptedBacktrack k)
    (method.acceptedCorrection k)

/-- A run has a uniform acceptance threshold if one positive constant `η` ensures that the
sufficient-decrease search returns a correction whenever the product `αₖ,ₗ * ‖g̃ₖ‖` is at most
`η` at a continuing positive stage. -/
def HasUniformAcceptanceThreshold
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β) :
    Prop :=
  ∃ η ∈ Set.Ioi (0 : ℝ),
    ∀ k l, 1 ≤ k → method.active (k + 1) →
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
          ‖method.reducedGradient k‖ ≤
        η →
      ∃ j,
        generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
            method.objective
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            β
            method.εBar
            method.maxCorrections
            method.iterate
            k
            l =
          some j

/-- The recorded accepted steplength is positive on
continuing stages. -/
lemma acceptedTrialStepSize_pos_of_continue
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    0 < method.acceptedTrialStepSize k := by
  -- The accepted steplength is the positive initial steplength divided by a positive dyadic
  -- factor.
  change
    0 <
      method.initialStepSize k / ((2 : ℝ) ^ method.acceptedBacktrack k)
  exact div_pos
    (method.initialStepSize_pos k hk hnext)
    (pow_pos (by norm_num) _)

/-- The accepted trial point satisfies the sufficient-decrease
inequality at every continuing stage. -/
lemma acceptedTrialPoint_sufficientDecrease
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    method.objective (method.acceptedTrialPoint k) ≤
      method.objective (method.iterate k) -
        (method.acceptedTrialStepSize k * β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) / 2 := by
  have hAccepted := method.acceptedCorrectionAt_eq_some k hk hnext
  -- Unfold the accepted search and read off the true sufficient-decrease branch.
  rw [generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease] at hAccepted
  classical
  cases
      hFirst :
        generalizedReducedGradientStageFirstResidualAcceptedCorrection
          method.constraint
          method.εBar
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.maxCorrections
          method.iterate
          k
          (method.acceptedBacktrack k)
    with
  | none =>
      simp [hFirst] at hAccepted
  | some j =>
      by_cases hDecrease :
          generalizedReducedGradientSufficientDecreaseAccepts
            method.objective
            method.iterate
            (generalizedReducedGradientStageTrialBasic
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate)
            (generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize)
            method.reducedGradient
            method.initialStepSize
            β
            k
            (method.acceptedBacktrack k)
            j
      · have hj :
          j = method.acceptedCorrection k := by
            have hSome : some j = some (method.acceptedCorrection k) := by
              simpa [hFirst, hDecrease] using hAccepted
            exact Option.some.inj hSome
        subst hj
        -- Normalize the public accepted-point aliases only after extracting the search witness.
        simpa [GRGSufficientDecreaseMethod.acceptedTrialPoint,
          GRGSufficientDecreaseMethod.acceptedTrialStepSize,
          generalizedReducedGradientSufficientDecreaseAccepts,
          generalizedReducedGradientStageTrialPoint,
          generalizedReducedGradientTrialPoint] using hDecrease
      · simp [hFirst, hDecrease] at hAccepted

/-- On every continuing stage, the accepted residual-corrected
trial point remains feasible for the equality constraints `c(x) = 0`. -/
lemma acceptedTrialPoint_constraint_eq_zero_of_continue
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    method.constraint (method.acceptedTrialPoint k) = 0 := by
  have hZero :
      method.constraint (method.iterate (k + 1)) = 0 :=
    method.constraint_iterate_eq_zero_of_active
      (k + 1)
      (Nat.succ_le_succ (Nat.zero_le k))
      hnext
  rw [method.iterate_succ_eq_acceptedTrialPoint k hk hnext] at hZero
  simpa [GRGSufficientDecreaseMethod.acceptedTrialPoint] using hZero

/-- A fixed accepted correction at depth `L` forces the
recorded accepted backtracking count to be at most `L`. -/
private lemma acceptedBacktrack_le_of_existsAcceptedCorrection
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    {k L : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1))
    (hAcceptedAtL :
      ∃ j,
        generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
            method.objective
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            β
            method.εBar
            method.maxCorrections
            method.iterate
            k
            L =
          some j) :
    method.acceptedBacktrack k ≤ L := by
  by_contra hNotLe
  have hEarlier :
      generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
          method.objective
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          β
          method.εBar
          method.maxCorrections
          method.iterate
          k
          L =
        none :=
    method.earlierBacktrackingRejected k hk hnext L (Nat.lt_of_not_ge hNotLe)
  rcases hAcceptedAtL with ⟨j, hj⟩
  rw [hEarlier] at hj
  simp at hj

/-- A uniform reciprocal bound on the initial
steplengths yields a uniform positive lower bound on those steplengths along continuing stages. -/
lemma initialStepSize_ge_uniform_of_boundedInverseNorm
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (hBoundedAlpha0Inv :
      ∃ C ∈ Set.Ici (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) → ‖(method.initialStepSize k)⁻¹‖ ≤ C) :
    ∃ a ∈ Set.Ioi (0 : ℝ),
      ∀ k, 1 ≤ k → method.active (k + 1) → a ≤ method.initialStepSize k := by
  rcases hBoundedAlpha0Inv with ⟨C, hCnonneg, hCbound⟩
  refine ⟨(max C 1)⁻¹, by
    have hMaxPos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    exact inv_pos.mpr hMaxPos, ?_⟩
  intro k hk hnext
  have hαpos : 0 < method.initialStepSize k := method.initialStepSize_pos k hk hnext
  have hInvLeC : (method.initialStepSize k)⁻¹ ≤ C := by
    have hNorm := hCbound k hk hnext
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hαpos] at hNorm
    exact hNorm
  have hInvLeMax : (method.initialStepSize k)⁻¹ ≤ max C 1 :=
    le_trans hInvLeC (le_max_left _ _)
  have hMul : 1 ≤ method.initialStepSize k * max C 1 :=
    (inv_le_iff_one_le_mul₀' hαpos).1 hInvLeMax
  have hMaxPos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  exact (inv_le_iff_one_le_mul₀ hMaxPos).2 (by simpa [mul_comm] using hMul)

/-- A uniform accepted backtracking depth together with a
uniform lower bound on the initial steplengths gives a uniform lower bound on the accepted
steplengths. -/
lemma acceptedTrialStepSize_ge_uniform_of_uniformAcceptedDepth
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (hBoundedAlpha0Inv :
      ∃ C ∈ Set.Ici (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) → ‖(method.initialStepSize k)⁻¹‖ ≤ C)
    (hUniformAcceptedDepth :
      ∃ L : ℕ,
        ∀ k, 1 ≤ k → method.active (k + 1) →
          ∃ j,
            generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
                method.objective
                method.constraint
                method.basicJacobian
                method.reducedGradient
                method.initialStepSize
                β
                method.εBar
                method.maxCorrections
                method.iterate
                k
                L =
              some j) :
    ∃ a ∈ Set.Ioi (0 : ℝ),
      ∀ k, 1 ≤ k → method.active (k + 1) → a ≤ method.acceptedTrialStepSize k := by
  rcases initialStepSize_ge_uniform_of_boundedInverseNorm
      method hBoundedAlpha0Inv with
    ⟨a0, ha0pos, hInitLower⟩
  rcases hUniformAcceptedDepth with ⟨L, hL⟩
  refine ⟨a0 / ((2 : ℝ) ^ L), by
    exact div_pos (show 0 < a0 from ha0pos) (pow_pos (by norm_num) _), ?_⟩
  intro k hk hnext
  have hBacktrackLe :
      method.acceptedBacktrack k ≤ L :=
    acceptedBacktrack_le_of_existsAcceptedCorrection method hk hnext (hL k hk hnext)
  have hInitPos : 0 < method.initialStepSize k := method.initialStepSize_pos k hk hnext
  have hInitLower' : a0 ≤ method.initialStepSize k := hInitLower k hk hnext
  have hInvPow :
      (1 : ℝ) / ((2 : ℝ) ^ L) ≤ (1 : ℝ) / ((2 : ℝ) ^ method.acceptedBacktrack k) := by
    have hPowLe :
        ((2 : ℝ) ^ method.acceptedBacktrack k) ≤ ((2 : ℝ) ^ L) := by
      exact pow_le_pow_right₀ (by norm_num) hBacktrackLe
    exact one_div_le_one_div_of_le (pow_pos (by norm_num) _) hPowLe
  have hScaledInv :
      method.initialStepSize k * ((1 : ℝ) / ((2 : ℝ) ^ L)) ≤
        method.initialStepSize k * ((1 : ℝ) / ((2 : ℝ) ^ method.acceptedBacktrack k)) :=
    mul_le_mul_of_nonneg_left hInvPow hInitPos.le
  have hScaledBase :
      a0 * ((1 : ℝ) / ((2 : ℝ) ^ L)) ≤
        method.initialStepSize k * ((1 : ℝ) / ((2 : ℝ) ^ L)) :=
    mul_le_mul_of_nonneg_right hInitLower' (by positivity)
  -- First lower the numerator using the uniform initial-step bound, then enlarge the reciprocal
  -- factor using `acceptedBacktrack k ≤ L`.
  calc
    a0 / ((2 : ℝ) ^ L) = a0 * ((1 : ℝ) / ((2 : ℝ) ^ L)) := by ring
    _ ≤ method.initialStepSize k * ((1 : ℝ) / ((2 : ℝ) ^ L)) := hScaledBase
    _ ≤ method.initialStepSize k * ((1 : ℝ) / ((2 : ℝ) ^ method.acceptedBacktrack k)) :=
      hScaledInv
    _ = method.acceptedTrialStepSize k := by
      simp [GRGSufficientDecreaseMethod.acceptedTrialStepSize,
        generalizedReducedGradientTrialStepSize, div_eq_mul_inv]

/-- Once the accepted steplengths are uniformly bounded
below, the sufficient-decrease inequality yields a uniform quadratic lower bound
on each recorded objective drop. -/
lemma quadraticDrop_of_uniformAcceptedDepth
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (hBoundedAlpha0Inv :
      ∃ C ∈ Set.Ici (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) → ‖(method.initialStepSize k)⁻¹‖ ≤ C)
    (hUniformAcceptedDepth :
      ∃ L : ℕ,
        ∀ k, 1 ≤ k → method.active (k + 1) →
          ∃ j,
            generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
                method.objective
                method.constraint
                method.basicJacobian
                method.reducedGradient
                method.initialStepSize
                β
                method.εBar
                method.maxCorrections
                method.iterate
                k
                L =
              some j)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ A ∈ Set.Ioi (0 : ℝ),
      ∀ k, 1 ≤ k → method.active (k + 1) →
        A * ‖method.reducedGradient k‖ ^ (2 : ℕ) ≤
          method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
  rcases
      acceptedTrialStepSize_ge_uniform_of_uniformAcceptedDepth
        method hBoundedAlpha0Inv hUniformAcceptedDepth with
    ⟨a, hapos, hStepLower⟩
  refine ⟨a * β / 2, by
    have ha : 0 < a := hapos
    exact div_pos (mul_pos ha hβ.1) (by norm_num), ?_⟩
  intro k hk hnext
  have hSuff := acceptedTrialPoint_sufficientDecrease method hk hnext
  have hStepLe :
      (a * β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) / 2 ≤
        (method.acceptedTrialStepSize k * β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) / 2 := by
    have hCore :
        a * β * ‖method.reducedGradient k‖ ^ (2 : ℕ) ≤
          method.acceptedTrialStepSize k * β * ‖method.reducedGradient k‖ ^ (2 : ℕ) := by
      have hStepScaled :
          a * (β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) ≤
            method.acceptedTrialStepSize k * (β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_right
          (hStepLower k hk hnext)
          (mul_nonneg hβ.1.le (by positivity))
      simpa [mul_assoc, mul_left_comm, mul_comm] using hStepScaled
    exact div_le_div_of_nonneg_right hCore (by norm_num : (0 : ℝ) ≤ 2)
  have hIterateEq :
      method.iterate (k + 1) = method.acceptedTrialPoint k :=
    method.iterate_succ_eq_acceptedTrialPoint k hk hnext
  -- Rewrite the next iterate as the accepted trial point and compare the guaranteed drop.
  have hDrop :
      (method.acceptedTrialStepSize k * β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) / 2 ≤
        method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
    rw [hIterateEq]
    linarith
  calc
    (a * β / 2) * ‖method.reducedGradient k‖ ^ (2 : ℕ)
        = (a * β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) / 2 := by ring
    _ ≤ (method.acceptedTrialStepSize k * β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) / 2 := hStepLe
    _ ≤ method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := hDrop

/-- The continuing zero-tolerance regime forces each
accepted sufficient-decrease step to lower the objective strictly along the shifted tail. -/
lemma objectiveStrictDecrease_succ
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hε : method.ε = 0)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k) :
    ∀ k : ℕ, method.objective (method.iterate (k + 2)) <
      method.objective (method.iterate (k + 1)) := by
  intro k
  have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hnext : method.active (k + 2) :=
    hNonterminating (k + 2) (Nat.succ_le_succ (Nat.zero_le (k + 1)))
  have hSuff := acceptedTrialPoint_sufficientDecrease method hk hnext
  have hStepPos : 0 < method.acceptedTrialStepSize (k + 1) :=
    acceptedTrialStepSize_pos_of_continue method hk hnext
  have hGradPos : 0 < ‖method.reducedGradient (k + 1)‖ := by
    have hActiveSucc :
        (1 ≤ k + 1 → method.active (k + 2)) ↔
          method.active (k + 1) ∧ method.ε < ‖method.reducedGradient (k + 1)‖ := by
      simpa using method.active_succ_iff (k + 1)
    have hContinue := hActiveSucc.mp (fun _ ↦ hnext)
    rw [hε] at hContinue
    exact hContinue.2
  have hPenaltyPos :
      0 <
        (method.acceptedTrialStepSize (k + 1) * β *
            ‖method.reducedGradient (k + 1)‖ ^ (2 : ℕ)) / 2 := by
    have hNormSqPos : 0 < ‖method.reducedGradient (k + 1)‖ ^ (2 : ℕ) := by
      positivity
    exact div_pos (mul_pos (mul_pos hStepPos hβ.1) hNormSqPos) (by norm_num)
  -- Replace the next iterate by the accepted trial point and use positivity of the
  -- sufficient-decrease penalty.
  calc
    method.objective (method.iterate (k + 2))
        = method.objective (method.acceptedTrialPoint (k + 1)) := by
            simpa [GRGSufficientDecreaseMethod.acceptedTrialPoint] using
              congrArg method.objective
                (method.iterate_succ_eq_acceptedTrialPoint (k + 1) hk hnext)
    _ < method.objective (method.iterate (k + 1)) := by
      linarith

/-- Relate the stage-local residual-acceptance predicate to
the search-level residual-acceptance predicate used by the modified sufficient-decrease method. -/
private lemma residualAcceptsAt_iff_stageResidualAccepts
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (k l j : ℕ) :
    generalizedReducedGradientResidualAcceptsAt
        method.constraint
        method.εBar
        (fun _ ↦ method.basicJacobian k)
        (fun _ ↦ method.reducedGradient k)
        (fun _ ↦ method.initialStepSize k)
        (method.iterate k)
        l
        j ↔
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        (generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate)
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize)
        k
        l
        j := by
  -- Normalize the stage aliases so both residual tests talk about the same trial point.
  simp [generalizedReducedGradientResidualAccepts, generalizedReducedGradientResidualAcceptsAt,
    generalizedReducedGradientTrialPointAt, generalizedReducedGradientTrialPoint,
    generalizedReducedGradientStageTrialBasic, generalizedReducedGradientStageTrialNonbasic,
    generalizedReducedGradientTrialNonbasicAt, generalizedReducedGradientTrialStepSize]

/-- If `j` is the first residual-acceptable correction in
the residual-search window `jStart, ..., jStart + remaining - 1`, then the auxiliary search
returns exactly `some j`. -/
private lemma firstResidualAcceptedCorrectionAux_eq_some_of_firstResidual
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (k l : ℕ) :
    ∀ jStart remaining j : ℕ,
      jStart ≤ j →
      j < jStart + remaining →
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        (generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate)
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize)
        k
        l
        j →
      (∀ i, jStart ≤ i → i < j →
        ¬ generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            (generalizedReducedGradientStageTrialBasic
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate)
            (generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize)
            k
            l
            i) →
      generalizedReducedGradientFirstResidualAcceptedCorrectionAux
          method.constraint
          method.εBar
          (fun _ ↦ method.basicJacobian k)
          (fun _ ↦ method.reducedGradient k)
          (fun _ ↦ method.initialStepSize k)
          (method.iterate k)
          l
          jStart
          remaining =
        some j := by
  intro jStart remaining j
  induction remaining generalizing jStart j with
  | zero =>
      intro hjLower hjUpper _hResidual _hEarlier
      have hjUpper' : j < jStart := by
        simpa using hjUpper
      exact (not_lt_of_ge hjLower hjUpper').elim
  | succ remaining ih =>
      intro hjLower hjUpper hResidual hEarlier
      by_cases hCurrent :
          generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            (generalizedReducedGradientStageTrialBasic
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate)
            (generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize)
            k
            l
            jStart
      · -- If the current correction already passes the residual test, minimality forces
        -- `j = jStart`.
        have hEq : j = jStart := by
          by_contra hEq
          have hjStart_lt_j : jStart < j := lt_of_le_of_ne hjLower (Ne.symm hEq)
          exact (hEarlier jStart le_rfl hjStart_lt_j hCurrent).elim
        subst hEq
        have hCurrentAt :
            generalizedReducedGradientResidualAcceptsAt
              method.constraint
              method.εBar
              (fun _ ↦ method.basicJacobian k)
              (fun _ ↦ method.reducedGradient k)
              (fun _ ↦ method.initialStepSize k)
              (method.iterate k)
              l
              j := (residualAcceptsAt_iff_stageResidualAccepts method k l j).2 hCurrent
        simp [generalizedReducedGradientFirstResidualAcceptedCorrectionAux, hCurrentAt]
      · -- Otherwise the auxiliary search skips `jStart` and recurses to `jStart + 1`.
        have hjStart_lt_j : jStart < j := by
          by_contra hNotLt
          have hj_le_jStart : j ≤ jStart := Nat.not_lt.mp hNotLt
          have hEq : j = jStart := le_antisymm hj_le_jStart hjLower
          subst hEq
          exact hCurrent hResidual
        have hjLower' : jStart + 1 ≤ j := Nat.succ_le_of_lt hjStart_lt_j
        have hjUpper' : j < (jStart + 1) + remaining := by
          omega
        have hEarlier' :
            ∀ i, jStart + 1 ≤ i → i < j →
              ¬ generalizedReducedGradientResidualAccepts
                  method.constraint
                  method.εBar
                  (generalizedReducedGradientStageTrialBasic
                    method.constraint
                    method.basicJacobian
                    method.reducedGradient
                    method.initialStepSize
                    method.iterate)
                  (generalizedReducedGradientStageTrialNonbasic
                    method.iterate
                    method.reducedGradient
                    method.initialStepSize)
                  k
                  l
                  i := by
          intro i hiLower hiLt
          exact hEarlier i (le_trans (Nat.le_succ _) hiLower) hiLt
        have hTail :=
          ih (jStart + 1) j hjLower' hjUpper' hResidual hEarlier'
        have hCurrentAt :
            ¬ generalizedReducedGradientResidualAcceptsAt
                method.constraint
                method.εBar
                (fun _ ↦ method.basicJacobian k)
                (fun _ ↦ method.reducedGradient k)
                (fun _ ↦ method.initialStepSize k)
                (method.iterate k)
                l
                jStart := by
          simpa [residualAcceptsAt_iff_stageResidualAccepts method k l jStart] using hCurrent
        simp [generalizedReducedGradientFirstResidualAcceptedCorrectionAux, hCurrentAt, hTail]

/-- Any residual-acceptable correction in the
public window `1, ..., method.maxCorrections` forces the residual search to return some
correction count. -/
lemma residualSearch_isSome_of_accepts
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    {k l j : ℕ}
    (hjLower : 1 ≤ j)
    (hjUpper : j ≤ method.maxCorrections)
    (hResidual :
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        (generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate)
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize)
        k
        l
        j) :
    ∃ j0,
      generalizedReducedGradientStageFirstResidualAcceptedCorrection
          method.constraint
          method.εBar
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.maxCorrections
          method.iterate
          k
          l =
        some j0 := by
  classical
  let P : ℕ → Prop := fun j0 ↦
    1 ≤ j0 ∧
      j0 ≤ method.maxCorrections ∧
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        (generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate)
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize)
        k
        l
        j0
  have hExists : ∃ j0, P j0 := ⟨j, hjLower, hjUpper, hResidual⟩
  let j0 := Nat.find hExists
  have hj0Spec : P j0 := Nat.find_spec hExists
  refine ⟨j0, ?_⟩
  -- Pick the minimal residual-acceptable correction so the exact auxiliary-search lemma applies.
  have hEarlier :
      ∀ i, 1 ≤ i → i < j0 →
        ¬ generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            (generalizedReducedGradientStageTrialBasic
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate)
            (generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize)
            k
            l
            i := by
    intro i hiLower hiLt hResidualI
    have hiMem : P i := ⟨hiLower, le_trans (Nat.le_of_lt hiLt) hj0Spec.2.1, hResidualI⟩
    exact (not_le_of_gt hiLt) (Nat.find_min' hExists hiMem)
  have hj0Upper' : j0 < 1 + method.maxCorrections := by
    omega
  have hAux :=
    firstResidualAcceptedCorrectionAux_eq_some_of_firstResidual method k l
      1
      method.maxCorrections
      j0
      hj0Spec.1
      hj0Upper'
      hj0Spec.2.2
      hEarlier
  simpa [generalizedReducedGradientStageFirstResidualAcceptedCorrection,
    generalizedReducedGradientFirstResidualAcceptedCorrection] using hAux

/-- If the very first public correction `j = 1`
already satisfies the residual test, then the residual search returns `some 1`. -/
private lemma residualSearch_eq_some_one
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (k l : ℕ)
    (hResidual :
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        (generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate)
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize)
        k
        l
        1) :
    generalizedReducedGradientStageFirstResidualAcceptedCorrection
        method.constraint
        method.εBar
        method.basicJacobian
        method.reducedGradient
        method.initialStepSize
        method.maxCorrections
        method.iterate
        k
        l =
      some 1 := by
  -- Start the auxiliary Step 5 search at `jStart = 1`; there are no earlier positive
  -- corrections to rule out.
  have hUpper : 1 < 1 + method.maxCorrections := by
    simpa using method.maxCorrections_pos
  have hAux :=
    firstResidualAcceptedCorrectionAux_eq_some_of_firstResidual method k l
      1
      method.maxCorrections
      1
      le_rfl
      hUpper
      hResidual
      (by
        intro i hiLower hiLt
        omega)
  simpa [generalizedReducedGradientStageFirstResidualAcceptedCorrection,
    generalizedReducedGradientFirstResidualAcceptedCorrection] using hAux

/-- If `j = 1` is already the first residual-acceptable
correction and it satisfies the sufficient-decrease inequality, then the
sufficient-decrease search accepts `j = 1`. -/
private lemma acceptedCorrection_eq_some_one
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (k l : ℕ)
    (hResidual :
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        (generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate)
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize)
        k
        l
        1)
    (hDecrease :
      generalizedReducedGradientSufficientDecreaseAccepts
        method.objective
        method.iterate
        (generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate)
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize)
        method.reducedGradient
        method.initialStepSize
        β
        k
        l
        1) :
    generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
        method.objective
        method.constraint
        method.basicJacobian
        method.reducedGradient
        method.initialStepSize
        β
        method.εBar
        method.maxCorrections
        method.iterate
        k
        l =
      some 1 := by
  have hFirst :
      generalizedReducedGradientStageFirstResidualAcceptedCorrection
          method.constraint
          method.εBar
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.maxCorrections
          method.iterate
          k
          l =
        some 1 :=
    residualSearch_eq_some_one method k l hResidual
  -- Once the Step 5 search returns `1`, the modified Step 7 branch accepts exactly when the
  -- sufficient-decrease predicate is true at that same witness.
  rw [generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease, hFirst]
  simp [hDecrease]

/-- The analytic threshold on
`generalizedReducedGradientTrialStepSize (αₖ⁽⁰⁾) l * ‖g̃ₖ‖` forces the recorded accepted
steplength product to dominate `min (αₖ⁽⁰⁾ * ‖g̃ₖ‖) (η / 2)`. -/
lemma acceptedStepMulNorm_ge_min_initial_or_threshold
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (hThreshold : method.HasUniformAcceptanceThreshold) :
    ∃ η ∈ Set.Ioi (0 : ℝ),
      ∀ k, 1 ≤ k → method.active (k + 1) →
        min (method.initialStepSize k * ‖method.reducedGradient k‖) (η / 2) ≤
          method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ := by
  rcases hThreshold with ⟨η, hηpos, hThreshold⟩
  refine ⟨η, hηpos, ?_⟩
  intro k hk hnext
  by_cases hBacktrackZero : method.acceptedBacktrack k = 0
  · -- If the accepted depth is `0`, the accepted steplength is the initial steplength itself.
    simpa [GRGSufficientDecreaseMethod.acceptedTrialStepSize,
      generalizedReducedGradientTrialStepSize, hBacktrackZero] using
      (min_le_left
        (method.initialStepSize k * ‖method.reducedGradient k‖)
        (η / 2))
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hBacktrackZero
    have hRejected :
        generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
            method.objective
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            β
            method.εBar
            method.maxCorrections
            method.iterate
            k
            m =
          none := by
      have hmLt : m < method.acceptedBacktrack k := by
        rw [hm]
        exact Nat.lt_succ_self m
      exact method.earlierBacktrackingRejected k hk hnext m hmLt
    have hEtaHalfLe :
        η / 2 ≤ method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ := by
      by_contra hNotLe
      have hAcceptedLt : method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ < η / 2 :=
        lt_of_not_ge hNotLe
      have hPrevLt :
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) m *
              ‖method.reducedGradient k‖ <
            η := by
        have hRewrite :
            generalizedReducedGradientTrialStepSize (method.initialStepSize k) m *
                ‖method.reducedGradient k‖ =
              2 * (method.acceptedTrialStepSize k * ‖method.reducedGradient k‖) := by
          -- One less backtracking step doubles the recorded accepted steplength.
          simp [GRGSufficientDecreaseMethod.acceptedTrialStepSize,
            generalizedReducedGradientTrialStepSize, hm]
          ring
        rw [hRewrite]
        nlinarith
      rcases hThreshold k m hk hnext hPrevLt.le with ⟨j, hj⟩
      rw [hRejected] at hj
      simp at hj
    calc
      min (method.initialStepSize k * ‖method.reducedGradient k‖) (η / 2)
          ≤ η / 2 := min_le_right _ _
      _ ≤ method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ := hEtaHalfLe

/-- A uniform acceptance threshold and `0 < β < 1` give a mixed quadratic-linear lower bound
on the objective drop at each continuing positive stage. -/
lemma acceptedObjectiveDrop_ge_min_initialMulSq_or_norm
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (hThreshold : method.HasUniformAcceptanceThreshold)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C ∈ Set.Ioi (0 : ℝ),
      ∀ k, 1 ≤ k → method.active (k + 1) →
        C *
            min
              (method.initialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ))
              (‖method.reducedGradient k‖) ≤
          method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
  rcases
      acceptedStepMulNorm_ge_min_initial_or_threshold method
        hThreshold with
    ⟨η, hηpos, hStepLower⟩
  have hEtaPos : 0 < η := hηpos
  let t : ℝ := min (1 : ℝ) (η / 2)
  have hcNonneg : 0 ≤ η / 2 := by
    nlinarith [hEtaPos]
  refine ⟨β * t / 2, by
    have htpos : 0 < t := by
      dsimp [t]
      exact lt_min zero_lt_one (by nlinarith [hEtaPos])
    exact div_pos (mul_pos hβ.1 htpos) (by norm_num), ?_⟩
  intro k hk hnext
  have hSuff := acceptedTrialPoint_sufficientDecrease method hk hnext
  have hStepPos : 0 < method.initialStepSize k := method.initialStepSize_pos k hk hnext
  have hNormNonneg : 0 ≤ ‖method.reducedGradient k‖ := norm_nonneg _
  let g : ℝ := ‖method.reducedGradient k‖
  let α : ℝ := method.initialStepSize k
  let c : ℝ := η / 2
  let s : ℝ := method.acceptedTrialStepSize k
  have hProdLower : min (α * g) c ≤ s * g := by
    simpa [g, α, c, s] using hStepLower k hk hnext
  have hProdScaled :
      (β / 2) * (g * min (α * g) c) ≤ (s * β * g ^ (2 : ℕ)) / 2 := by
    have hMul :
        g * min (α * g) c ≤ g * (s * g) := by
      exact mul_le_mul_of_nonneg_left hProdLower hNormNonneg
    have hβhalfNonneg : 0 ≤ β / 2 := by
      nlinarith [hβ.1]
    have hScaled :
        (β / 2) * (g * min (α * g) c) ≤
          (β / 2) * (g * (s * g)) :=
      mul_le_mul_of_nonneg_left hMul hβhalfNonneg
    calc
      (β / 2) * (g * min (α * g) c)
          ≤ (β / 2) * (g * (s * g)) := hScaled
      _ = (s * β * g ^ (2 : ℕ)) / 2 := by
        dsimp [g]
        ring
  have hDrop :
      (s * β * g ^ (2 : ℕ)) / 2 ≤
        method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
    have hIterateEq :
        method.iterate (k + 1) = method.acceptedTrialPoint k :=
      method.iterate_succ_eq_acceptedTrialPoint k hk hnext
    rw [← hIterateEq] at hSuff
    nlinarith
  have hMinNonneg :
      0 ≤ min (α * g ^ (2 : ℕ)) g := by
    exact le_min (mul_nonneg hStepPos.le (pow_nonneg hNormNonneg _)) hNormNonneg
  have htNonneg : 0 ≤ t := by
    dsimp [t]
    exact le_min (show (0 : ℝ) ≤ 1 by norm_num) hcNonneg
  have htLeOne : t ≤ 1 := by
    dsimp [t]
    exact min_le_left _ _
  have htLeC : t ≤ c := by
    dsimp [t]
    exact min_le_right _ _
  have hMixedLe :
      t * min (α * g ^ (2 : ℕ)) g ≤
        min (α * g ^ (2 : ℕ)) (c * g) := by
    apply le_min
    · calc
        t * min (α * g ^ (2 : ℕ)) g
            ≤ 1 * min (α * g ^ (2 : ℕ)) g := by
              gcongr
        _ = min (α * g ^ (2 : ℕ)) g := by ring
        _ ≤ α * g ^ (2 : ℕ) := min_le_left _ _
    · calc
        t * min (α * g ^ (2 : ℕ)) g
            ≤ c * min (α * g ^ (2 : ℕ)) g := by
              gcongr
        _ ≤ c * g := by
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) hcNonneg
  have hRewriteMin :
      min (α * g ^ (2 : ℕ)) (c * g) = g * min (α * g) c := by
    rw [mul_min_of_nonneg _ _ hNormNonneg]
    have hLeft : α * g ^ (2 : ℕ) = g * (α * g) := by ring
    have hRight : c * g = g * c := by ring
    rw [hLeft, hRight]
  calc
    (β * t / 2) * min (method.initialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ))
        (‖method.reducedGradient k‖)
        = (β / 2) * (t * min (α * g ^ (2 : ℕ)) g) := by
            dsimp [t, α, g]
            ring
    _ ≤ (β / 2) * min (α * g ^ (2 : ℕ)) (c * g) := by
      exact mul_le_mul_of_nonneg_left hMixedLe (by nlinarith [hβ.1])
    _ = (β / 2) * (g * min (α * g) c) := by rw [hRewriteMin]
    _ ≤ (s * β * g ^ (2 : ℕ)) / 2 := hProdScaled
    _ ≤ method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := hDrop

end GRGSufficientDecreaseMethod
