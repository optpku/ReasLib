/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
public import ReasLib.Optimization.LineSearch.NormSquared

/-!
# The conjugate subgradient method

The search direction combines the negative current subgradient with retained
directions orthogonal to that subgradient. A trial meets either a sufficient
decrease condition or a short-step bound. The iterate moves to the trial point
if an endpoint subgradient passes the acceptance test and stays in place
otherwise.

The run records a stopping test based on the direction norm and retains
indices whose iterates lie within the prescribed distance of the new point.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 14.
-/

@[expose] public section

noncomputable section

namespace ConjugateSubgradientMethod

variable {n : ℕ}

/-- The conjugate direction combination is `-g_k + ∑_{i ∈ I_k ∖ {k}} β_(k,i) d_i`,
using the active set `I_k` and conjugacy coefficients `β_(k,i)`. -/
def directionCombination
    (subgradient : ℕ → EuclideanSpace ℝ (Fin n))
    (activeSet : ℕ → Finset ℕ)
    (conjugateCoefficient : ℕ → ℕ → ℝ)
    (direction : ℕ → EuclideanSpace ℝ (Fin n))
    (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  -subgradient k +
    Finset.sum ((activeSet k).erase k) (fun i ↦ conjugateCoefficient k i • direction i)

/-- The direction combination expands to the negative current subgradient plus the
weighted sum of directions indexed by the active set with the current index erased. -/
theorem directionCombination_eq
    (subgradient : ℕ → EuclideanSpace ℝ (Fin n))
    (activeSet : ℕ → Finset ℕ)
    (conjugateCoefficient : ℕ → ℕ → ℝ)
    (direction : ℕ → EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    directionCombination
        subgradient activeSet conjugateCoefficient direction k =
      -subgradient k +
        Finset.sum ((activeSet k).erase k) (fun i ↦ conjugateCoefficient k i • direction i) :=
  rfl

/-- The direction update equates the current direction with the active-set combination
and requires the current subgradient to be orthogonal to each retained direction
indexed by `I_k ∖ {k}`. -/
def IsDirectionUpdate
    (subgradient : ℕ → EuclideanSpace ℝ (Fin n))
    (activeSet : ℕ → Finset ℕ)
    (conjugateCoefficient : ℕ → ℕ → ℝ)
    (direction : ℕ → EuclideanSpace ℝ (Fin n))
    (k : ℕ) : Prop :=
  direction k =
      directionCombination
        subgradient activeSet conjugateCoefficient direction k ∧
    ∀ i ∈ (activeSet k).erase k, inner ℝ (subgradient k) (direction i) = 0

/-- The direction update holds exactly when the combination equation and all the
retained-direction orthogonality equations hold. -/
theorem isDirectionUpdate_iff
    (subgradient : ℕ → EuclideanSpace ℝ (Fin n))
    (activeSet : ℕ → Finset ℕ)
    (conjugateCoefficient : ℕ → ℕ → ℝ)
    (direction : ℕ → EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    IsDirectionUpdate
        subgradient activeSet conjugateCoefficient direction k ↔
      direction k =
          directionCombination
            subgradient activeSet conjugateCoefficient direction k ∧
        ∀ i ∈ (activeSet k).erase k, inner ℝ (subgradient k) (direction i) = 0 :=
  Iff.rfl

/-- A trial point `y = x + α • d` satisfies either sufficient descent or the short-step
bound `‖y - x‖ ≤ m₃ * ε`. -/
def IsTrialStep
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x y d : EuclideanSpace ℝ (Fin n))
    (α m₂ m₃ ε : ℝ) : Prop :=
  y = x + α • d ∧
    (SatisfiesSufficientDescentStep f x y d α m₂ ∨ ‖y - x‖ ≤ m₃ * ε)

/-- The trial-step predicate is equivalent to the trial-point equation together with
the disjunction of sufficient descent and short distance. -/
theorem isTrialStep_iff
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x y d : EuclideanSpace ℝ (Fin n))
    (α m₂ m₃ ε : ℝ) :
    IsTrialStep f x y d α m₂ m₃ ε ↔
      y = x + α • d ∧
        (SatisfiesSufficientDescentStep f x y d α m₂ ∨ ‖y - x‖ ≤ m₃ * ε) :=
  Iff.rfl

/-- An accepting trial point has a subgradient `g ∈ ∂ f(y)` satisfying the endpoint
acceptance inequality for `d` and `m₁`. -/
def HasAcceptingSubgradient
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y d : EuclideanSpace ℝ (Fin n)) (m₁ : ℝ) : Prop :=
  ∃ g : EuclideanSpace ℝ (Fin n),
    g ∈ innerProductSubdifferentialAt f y ∧ SatisfiesConjugateSubgradientAcceptanceTest g d m₁

/-- The acceptance predicate holds exactly when some vector in the subdifferential at
the trial point passes the endpoint test. -/
theorem hasAcceptingSubgradient_iff
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y d : EuclideanSpace ℝ (Fin n)) (m₁ : ℝ) :
    HasAcceptingSubgradient f y d m₁ ↔
      ∃ g : EuclideanSpace ℝ (Fin n),
        g ∈ innerProductSubdifferentialAt f y ∧ SatisfiesConjugateSubgradientAcceptanceTest g d m₁ :=
  Iff.rfl

end ConjugateSubgradientMethod

/-- A one-based conjugate subgradient run for `f : ℝ^n → ℝ` records an initial point
`x₁`, subgradients `g_k` with `g₁ ∈ ∂ f(x₁)`, and an initial active set `I₁ = {1}`.
Its parameters satisfy `0 < m₂ < m₁ < 1 / 2`, `0 < m₃ < 1`, `ε > 0`, and `η > 0`.
The run starts with `d₁ = -g₁`. Every subsequent direction is the active-set combination
with coefficients `β_(k,i)`, and `g_k` is orthogonal to the retained directions. On a
continuing stage `1 ≤ k` with `η < ‖d_k‖`, the trial point `y_k` meets the trial-step
conditions and `g_(k + 1) ∈ ∂ f(y_k)`. If an accepting subgradient exists, the recorded
successor subgradient passes the endpoint test and the iterate advances to `y_k`.
Otherwise the iterate stays at `x_k`. The next active set retains the indices in
`insert (k + 1) I_k` whose iterates are within `ε` of `x_(k + 1)`. -/
structure ConjugateSubgradientMethod (n : ℕ) where
  objective : EuclideanSpace ℝ (Fin n) → ℝ
  initialPoint : EuclideanSpace ℝ (Fin n)
  subgradient : ℕ → EuclideanSpace ℝ (Fin n)
  m₁ : ℝ
  m₂ : ℝ
  m₃ : ℝ
  ε : ℝ
  η : ℝ
  iterate : ℕ → EuclideanSpace ℝ (Fin n)
  trialPoint : ℕ → EuclideanSpace ℝ (Fin n)
  direction : ℕ → EuclideanSpace ℝ (Fin n)
  stepSize : ℕ → ℝ
  activeSet : ℕ → Finset ℕ
  conjugateCoefficient : ℕ → ℕ → ℝ
  m₂_pos : 0 < m₂
  m₂_lt_m₁ : m₂ < m₁
  m₁_lt_one_half : m₁ < 1 / 2
  m₃_pos : 0 < m₃
  m₃_lt_one : m₃ < 1
  ε_pos : 0 < ε
  η_pos : 0 < η
  iterate_one : iterate 1 = initialPoint
  subgradient_one_mem : subgradient 1 ∈ innerProductSubdifferentialAt objective initialPoint
  activeSet_one : activeSet 1 = ({1} : Finset ℕ)
  direction_one : direction 1 = -subgradient 1
  stepTwoSpec :
    ∀ k, 1 < k →
      ConjugateSubgradientMethod.IsDirectionUpdate
        subgradient
        activeSet
        conjugateCoefficient
        direction
        k
  trialStep :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      ConjugateSubgradientMethod.IsTrialStep
        objective
        (iterate k)
        (trialPoint k)
        (direction k)
        (stepSize k)
        m₂
        m₃
        ε
  trialSubgradient_mem :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      subgradient (k + 1) ∈ innerProductSubdifferentialAt objective (trialPoint k)
  subgradient_succ_accepts_of_hasAcceptingBundleSubgradient :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      ConjugateSubgradientMethod.HasAcceptingSubgradient
        objective (trialPoint k) (direction k) m₁ →
        SatisfiesConjugateSubgradientAcceptanceTest (subgradient (k + 1)) (direction k) m₁
  iterate_succ_of_accepting :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      ConjugateSubgradientMethod.HasAcceptingSubgradient
        objective (trialPoint k) (direction k) m₁ →
        iterate (k + 1) = trialPoint k
  iterate_succ_of_rejecting :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      ¬ ConjugateSubgradientMethod.HasAcceptingSubgradient
        objective (trialPoint k) (direction k) m₁ →
        iterate (k + 1) = iterate k
  activeSet_succ :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      activeSet (k + 1) =
        (insert (k + 1) (activeSet k)).filter
          (fun i ↦ ‖iterate i - iterate (k + 1)‖ ≤ ε)

namespace ConjugateSubgradientMethod

variable {n : ℕ}

/-- The real-valued objective function recorded by the conjugate subgradient run. -/
def objectiveFunction (method : ConjugateSubgradientMethod n) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  method.objective

/-- The objective function view evaluates to the recorded objective at `x`. -/
theorem objectiveFunction_apply
    (method : ConjugateSubgradientMethod n) (x : EuclideanSpace ℝ (Fin n)) :
    method.objectiveFunction x = method.objective x :=
  rfl

/-- `method.shiftedIterate k` is the iterate sequence reindexed from stage `1`, i.e.
`x_(k + 1)`. -/
def shiftedIterate (method : ConjugateSubgradientMethod n) : ℕ → EuclideanSpace ℝ (Fin n) :=
  fun k ↦ method.iterate (k + 1)

/-- The shifted iterate at index `k` is the recorded iterate at stage `k + 1`. -/
theorem shiftedIterate_apply (method : ConjugateSubgradientMethod n) (k : ℕ) :
    method.shiftedIterate k = method.iterate (k + 1) :=
  rfl

/-- The run meets the stopping test at `k` when `‖d_k‖ ≤ η`. -/
def stopsAt (method : ConjugateSubgradientMethod n) (k : ℕ) : Prop :=
  ‖method.direction k‖ ≤ method.η

/-- The drop set consists of the indices in `insert (k + 1) I_k` whose iterates
are more than `ε` away from `x_(k + 1)`. -/
def dropSetAt
    (method : ConjugateSubgradientMethod n) (k : ℕ) : Finset ℕ :=
  (insert (k + 1) (method.activeSet k)).filter
    (fun i ↦ method.ε < ‖method.iterate i - method.iterate (k + 1)‖)

/-- The stopping predicate is equivalent to the direction norm bound `‖d_k‖ ≤ η`. -/
theorem stopsAt_iff
    (method : ConjugateSubgradientMethod n) (k : ℕ) :
    stopsAt method k ↔ ‖method.direction k‖ ≤ method.η :=
  Iff.rfl

/-- An index is dropped exactly when it is in the augmented active set and its
iterate is strictly farther than `ε` from the successor iterate. -/
theorem mem_dropSetAt_iff
    (method : ConjugateSubgradientMethod n) (k i : ℕ) :
    i ∈ dropSetAt method k ↔
      i ∈ insert (k + 1) (method.activeSet k) ∧
        method.ε < ‖method.iterate i - method.iterate (k + 1)‖ := by
  simp [dropSetAt]

/-- The initial direction is the restart direction `d₁ = -g₁`. -/
theorem direction_one_eq_neg_subgradient
    (method : ConjugateSubgradientMethod n) :
    method.direction 1 = -method.subgradient 1 :=
  method.direction_one

/-- At every stage `k > 1`, the run satisfies the direction combination and
retained-direction orthogonality conditions. -/
theorem isDirectionUpdate_at
    (method : ConjugateSubgradientMethod n) {k : ℕ} (hk : 1 < k) :
    IsDirectionUpdate
      method.subgradient
      method.activeSet
      method.conjugateCoefficient
      method.direction
      k :=
  method.stepTwoSpec k hk

/-- At every stage `k > 1`, the run's direction equals the active-set combination
`-g_k + ∑_{i ∈ I_k ∖ {k}} β_(k,i) d_i`. -/
theorem direction_eq_combination
    (method : ConjugateSubgradientMethod n) {k : ℕ} (hk : 1 < k) :
    method.direction k =
      directionCombination
        method.subgradient
        method.activeSet
        method.conjugateCoefficient
        method.direction
        k :=
  (isDirectionUpdate_iff
      method.subgradient
      method.activeSet
      method.conjugateCoefficient
      method.direction
      k).1 (method.stepTwoSpec k hk) |>.1

/-- At every stage `k > 1`, the subgradient `g_k` is orthogonal to each retained
direction `d_i` with `i ∈ I_k ∖ {k}`. -/
theorem inner_subgradient_direction_eq_zero
    (method : ConjugateSubgradientMethod n) {k i : ℕ}
    (hk : 1 < k) (hi : i ∈ (method.activeSet k).erase k) :
    inner ℝ (method.subgradient k) (method.direction i) = 0 :=
  (isDirectionUpdate_iff
      method.subgradient
      method.activeSet
      method.conjugateCoefficient
      method.direction
      k).1 (method.stepTwoSpec k hk) |>.2 i hi

/-- At the initial point `x₁`, the recorded vector `g₁` is a subgradient of
`method.objective`. -/
theorem subgradient_one_mem_at_initialPoint
    (method : ConjugateSubgradientMethod n) :
    method.subgradient 1 ∈ innerProductSubdifferentialAt method.objective method.initialPoint :=
  method.subgradient_one_mem

/-- At a continuing stage `1 ≤ k` with `η < ‖d_k‖`, the trial point is `x_k + α_k • d_k`. -/
theorem trialPoint_eq_add_smul_direction
    (method : ConjugateSubgradientMethod n) {k : ℕ}
    (hk : 1 ≤ k) (hcontinue : method.η < ‖method.direction k‖) :
    method.trialPoint k = method.iterate k + method.stepSize k • method.direction k :=
  ((isTrialStep_iff
      method.objective
      (method.iterate k)
      (method.trialPoint k)
      (method.direction k)
      (method.stepSize k)
      method.m₂
      method.m₃
      method.ε).1 (method.trialStep k hk hcontinue)).1

/-- At a continuing stage `1 ≤ k` with `η < ‖d_k‖`, the successor subgradient
`g_(k + 1)` belongs to the objective's subdifferential at the trial point `y_k`. -/
theorem subgradient_succ_mem_at_trialPoint
    (method : ConjugateSubgradientMethod n) {k : ℕ}
    (hk : 1 ≤ k) (hcontinue : method.η < ‖method.direction k‖) :
    method.subgradient (k + 1) ∈ innerProductSubdifferentialAt method.objective (method.trialPoint k) :=
  method.trialSubgradient_mem k hk hcontinue

/-- At a continuing stage `1 ≤ k` with `η < ‖d_k‖`, the existence of an accepting
subgradient at the trial point implies that `g_(k + 1)` itself passes the endpoint test. -/
theorem subgradient_succ_accepts
    (method : ConjugateSubgradientMethod n) {k : ℕ}
    (hk : 1 ≤ k) (hcontinue : method.η < ‖method.direction k‖)
    (haccept :
      HasAcceptingSubgradient
        method.objective
        (method.trialPoint k)
        (method.direction k)
        method.m₁) :
    SatisfiesConjugateSubgradientAcceptanceTest
      (method.subgradient (k + 1))
      (method.direction k)
      method.m₁ :=
  method.subgradient_succ_accepts_of_hasAcceptingBundleSubgradient k hk hcontinue haccept

/-- At a continuing stage `1 ≤ k` with `η < ‖d_k‖`, the next iterate is the trial
point if an accepting subgradient exists, and is the current iterate otherwise. -/
theorem iterate_succ_eq_trialPoint_or_self
    (method : ConjugateSubgradientMethod n) {k : ℕ}
    (hk : 1 ≤ k) (hcontinue : method.η < ‖method.direction k‖) :
    (HasAcceptingSubgradient
        method.objective
        (method.trialPoint k)
        (method.direction k)
        method.m₁ ∧
      method.iterate (k + 1) = method.trialPoint k) ∨
    (¬ HasAcceptingSubgradient
        method.objective
        (method.trialPoint k)
        (method.direction k)
        method.m₁ ∧
      method.iterate (k + 1) = method.iterate k) := by
  by_cases haccept :
      HasAcceptingSubgradient
        method.objective
        (method.trialPoint k)
        (method.direction k)
        method.m₁
  · exact Or.inl ⟨haccept, method.iterate_succ_of_accepting k hk hcontinue haccept⟩
  · exact Or.inr ⟨haccept, method.iterate_succ_of_rejecting k hk hcontinue haccept⟩

end ConjugateSubgradientMethod
