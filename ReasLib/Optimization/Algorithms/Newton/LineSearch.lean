/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Optimization.LineSearch.Step

/-!
# Newton iteration with exact line search

When the gradient norm exceeds the stopping tolerance, the direction
solves the Hessian equation with the negative gradient as right-hand side.
The step size minimizes the objective along the resulting ray over
nonnegative step sizes, so every active step weakly decreases the
objective. The trajectory records the gradient-norm stopping test and
characterizes finite runs by a terminal index with a constant tail.
Stopping at zero tolerance implies stationarity.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming* (2006), Chapter 3
-/

@[expose] public section

noncomputable section

open scoped Gradient

namespace Newton

/-- A Newton trajectory with exact line search records a tolerance
`ε ≥ 0`, an initial point `x₀ : ℝⁿ`, iterates `x k`, explicit gradient data `g k`,
Newton directions `d k`, step sizes `α k`, and Hessian operators `G k` satisfying
`x 0 = x₀`. At every index `k`, `g k` is the gradient of `f` at `x k`; at every
active index with `ε < ‖g k‖`, the operator `G k` is the Hessian of `f` at `x k`,
the Newton equation `G k (d k) = -g k` is solved, `α k` is an exact line-search
minimizer of
`a ↦ f (x k + a • d k)` on `Set.Ici 0`, and the next iterate is
`x (k + 1) = x k + α k • d k`. -/
structure LineSearchData (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) where
  /-- The tolerance for the gradient-norm stopping test. -/
  ε : ℝ
  /-- The prescribed starting point. -/
  x0 : EuclideanSpace ℝ (Fin n)
  /-- The iterate sequence. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- The gradient vector at each iterate. -/
  g : ℕ → EuclideanSpace ℝ (Fin n)
  /-- The search direction at each iterate. -/
  d : ℕ → EuclideanSpace ℝ (Fin n)
  /-- The line-search step size at each iterate. -/
  α : ℕ → ℝ
  /-- The sequence of recorded Hessian operators. -/
  G : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  /-- The stopping tolerance is nonnegative. -/
  eps_nonneg : 0 ≤ ε
  /-- The iterate at index zero is the starting point. -/
  x_zero : x 0 = x0
  /-- Every recorded gradient is the gradient of the objective at its iterate. -/
  hasGradientAt : ∀ k : ℕ, HasGradientAt f (g k) (x k)
  /-- At an active index the recorded Hessian is the derivative of the gradient. -/
  hessian : ∀ k : ℕ, ε < ‖g k‖ → HasFDerivAt (∇ f) (G k) (x k)
  /-- At an active index the direction solves the Newton equation. -/
  linearSystem : ∀ k : ℕ, ε < ‖g k‖ → G k (d k) = -g k
  /-- At an active index the step size minimizes the search profile on the nonnegative ray. -/
  exactLineSearch : ∀ k : ℕ, ε < ‖g k‖ →
      IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k)
  /-- At an active index the next iterate adds the scaled direction to the current iterate. -/
  update : ∀ k : ℕ, ε < ‖g k‖ → x (k + 1) = x k + α k • d k

/-- A callable Newton trajectory for an objective on Euclidean space, with a gradient-norm
stopping tolerance and exact minimization over nonnegative step sizes at every active index. -/
def LineSearchIteration (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Type :=
  LineSearchData n f

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Regard recorded Newton data and its laws as an iteration with the same iterate sequence. -/
def LineSearchData.toIteration (data : LineSearchData n f) : LineSearchIteration n f :=
  data

namespace LineSearchIteration

/-- Construct a Newton trajectory from the supplied tolerance, initial point, and sequences,
with the gradient law at every index and the Hessian, Newton equation, exact line-search,
and update laws at each index where the gradient norm exceeds the tolerance. -/
def mk
    (ε : ℝ)
    (x0 : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (g : ℕ → EuclideanSpace ℝ (Fin n))
    (d : ℕ → EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ)
    (G : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (eps_nonneg : 0 ≤ ε)
    (x_zero : x 0 = x0)
    (hasGradientAt : ∀ k : ℕ, HasGradientAt f (g k) (x k))
    (hessian : ∀ k : ℕ, ε < ‖g k‖ → HasFDerivAt (∇ f) (G k) (x k))
    (linearSystem : ∀ k : ℕ, ε < ‖g k‖ → G k (d k) = -g k)
    (exactLineSearch : ∀ k : ℕ, ε < ‖g k‖ →
      IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k))
    (update : ∀ k : ℕ, ε < ‖g k‖ → x (k + 1) = x k + α k • d k)
    : LineSearchIteration n f :=
  (LineSearchData.mk ε x0 x g d α G eps_nonneg x_zero hasGradientAt
    hessian linearSystem exactLineSearch update).toIteration

/-- The tolerance for the gradient-norm stopping test. -/
def ε (A : LineSearchIteration n f) : ℝ :=
  LineSearchData.ε A

/-- The prescribed starting point. -/
def x0 (A : LineSearchIteration n f) : EuclideanSpace ℝ (Fin n) :=
  LineSearchData.x0 A

/-- The iterate sequence. -/
def x (A : LineSearchIteration n f) : ℕ → EuclideanSpace ℝ (Fin n) :=
  LineSearchData.x A

/-- The gradient vector at each iterate. -/
def g (A : LineSearchIteration n f) : ℕ → EuclideanSpace ℝ (Fin n) :=
  LineSearchData.g A

/-- The search direction at each iterate. -/
def d (A : LineSearchIteration n f) : ℕ → EuclideanSpace ℝ (Fin n) :=
  LineSearchData.d A

/-- The line-search step size at each iterate. -/
def α (A : LineSearchIteration n f) : ℕ → ℝ :=
  LineSearchData.α A

/-- The sequence of recorded Hessian operators. -/
def G (A : LineSearchIteration n f) : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  LineSearchData.G A

/-- The stopping tolerance is nonnegative. -/
theorem eps_nonneg (A : LineSearchIteration n f) :
    0 ≤ A.ε :=
  LineSearchData.eps_nonneg A

/-- The iterate at index zero is the starting point. -/
theorem x_zero (A : LineSearchIteration n f) :
    A.x 0 = A.x0 :=
  LineSearchData.x_zero A

/-- Every recorded gradient is the gradient of the objective at its iterate. -/
theorem hasGradientAt (A : LineSearchIteration n f) :
    ∀ k : ℕ, HasGradientAt f (A.g k) (A.x k) :=
  LineSearchData.hasGradientAt A

/-- At an active index the recorded Hessian is the derivative of the gradient. -/
theorem hessian (A : LineSearchIteration n f) :
    ∀ k : ℕ, A.ε < ‖A.g k‖ → HasFDerivAt (∇ f) (A.G k) (A.x k) :=
  LineSearchData.hessian A

/-- At an active index the direction solves the Newton equation. -/
theorem linearSystem (A : LineSearchIteration n f) :
    ∀ k : ℕ, A.ε < ‖A.g k‖ → A.G k (A.d k) = -A.g k :=
  LineSearchData.linearSystem A

/-- At an active index the step size minimizes the search profile on the nonnegative ray. -/
theorem exactLineSearch (A : LineSearchIteration n f) :
    ∀ k : ℕ, A.ε < ‖A.g k‖ →
      IsExactLineSearchStepOnNonnegativeRay f (A.x k) (A.d k) (A.α k) :=
  LineSearchData.exactLineSearch A

/-- At an active index the next iterate adds the scaled direction to the current iterate. -/
theorem update (A : LineSearchIteration n f) :
    ∀ k : ℕ, A.ε < ‖A.g k‖ → A.x (k + 1) = A.x k + A.α k • A.d k :=
  LineSearchData.update A

/-- The sequence of iterates generated by the Newton trajectory. -/
def iterates (A : LineSearchIteration n f) : ℕ → EuclideanSpace ℝ (Fin n) :=
  A.x

/-- A Newton trajectory evaluates as its iterate sequence. -/
instance instCoeFun : CoeFun (LineSearchIteration n f) (fun _ ↦ ℕ → EuclideanSpace ℝ (Fin n)) where
  coe := iterates

/-- Evaluating a Newton method with line search as a function returns its iterate sequence. -/
theorem coe_apply
    (A : LineSearchIteration n f) (k : ℕ) :
    A k = A.x k :=
  rfl

/-- The explicit gradient data in a Newton method with line search agrees with
the canonical gradient `∇ f` at every iterate. -/
theorem gradient_eq
    (A : LineSearchIteration n f) (k : ℕ) :
    ∇ f (A.x k) = A.g k :=
  (A.hasGradientAt k).gradient

/-- The stopping condition for a Newton method with line search iterate is
`‖g k‖ ≤ ε`. -/
def terminatedAt
    (A : LineSearchIteration n f) (k : ℕ) : Prop :=
  ‖A.g k‖ ≤ A.ε

/-- `terminatedAt` unfolds to the gradient-norm stopping test. -/
theorem terminatedAt_iff
    (A : LineSearchIteration n f) (k : ℕ) :
    A.terminatedAt k ↔ ‖A.g k‖ ≤ A.ε :=
  Iff.rfl

/-- If the gradient-norm stop test holds at zero tolerance, the recorded gradient vector vanishes. -/
theorem g_eq_zero_of_terminatedAt_zeroTolerance
    (A : LineSearchIteration n f) {k : ℕ}
    (hε : A.ε = 0) (hk : A.terminatedAt k) :
    A.g k = 0 := by
  rw [A.terminatedAt_iff, hε] at hk
  exact norm_eq_zero.mp <| le_antisymm hk (norm_nonneg _)

/-- If the gradient-norm stop test holds at zero tolerance, the objective has zero
Fréchet derivative at the current iterate. -/
theorem hasFDerivAt_zero_of_terminatedAt_zeroTolerance
    (A : LineSearchIteration n f) {k : ℕ} (hε : A.ε = 0) (hk : A.terminatedAt k) :
    HasFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (A k) := by
  have hg := A.g_eq_zero_of_terminatedAt_zeroTolerance hε hk
  have hGrad : HasGradientAt f 0 (A.x k) := hg ▸ A.hasGradientAt k
  simpa only [coe_apply, map_zero] using hGrad.hasFDerivAt

/-- `A.IsTerminalIndex k` means that the gradient-norm stop test holds at `k`
and the iterate sequence stays constant afterwards, so the recorded `ℕ`-indexed data
encodes a finite run with last generated iterate `A.x k`. -/
def IsTerminalIndex
    (A : LineSearchIteration n f) (k : ℕ) : Prop :=
  A.terminatedAt k ∧ ∀ t : ℕ, k ≤ t → A t = A k

/-- `A.IsTerminalIndex k` unfolds to the stop test at `k` together with a constant
iterate tail after `k`. -/
theorem isTerminalIndex_iff
    (A : LineSearchIteration n f) (k : ℕ) :
    A.IsTerminalIndex k ↔ A.terminatedAt k ∧ ∀ t : ℕ, k ≤ t → A t = A k :=
  Iff.rfl

/-- A finite Newton trajectory has a terminal iterate `k` satisfying the stop
test, after which the iterate sequence stays constant. -/
def IsFiniteSequence
    (A : LineSearchIteration n f) : Prop :=
  ∃ k, A.IsTerminalIndex k

/-- `A.DoesNotTerminate` means that the gradient-norm stop test
`‖g k‖ ≤ ε` fails at every index. -/
def DoesNotTerminate
    (A : LineSearchIteration n f) : Prop :=
  ∀ k, ¬ A.terminatedAt k

/-- Unfolding `A.DoesNotTerminate` says that every iterate fails the gradient-norm stop test. -/
theorem doesNotTerminate_iff
    (A : LineSearchIteration n f) :
    A.DoesNotTerminate ↔ ∀ k, ¬ A.terminatedAt k :=
  Iff.rfl

/-- A Newton trajectory is infinite if no index satisfies the stop test and begins a constant tail. -/
def IsInfiniteSequence
    (A : LineSearchIteration n f) : Prop :=
  ¬ A.IsFiniteSequence

/-- Unfolding `A.IsInfiniteSequence` says that `A` has no terminal iterate. -/
theorem isInfiniteSequence_iff
    (A : LineSearchIteration n f) :
    A.IsInfiniteSequence ↔ ∀ k, ¬ A.IsTerminalIndex k := by
  constructor
  · intro hA k hk
    exact hA ⟨k, hk⟩
  · intro hA hFinite
    rcases hFinite with ⟨k, hk⟩
    exact hA k hk

/-- If the gradient-norm stop test fails at every index, there is no terminal index. -/
theorem isInfiniteSequence_of_doesNotTerminate
    (A : LineSearchIteration n f) (hNoTerminate : A.DoesNotTerminate) :
    A.IsInfiniteSequence := by
  intro hFinite
  rcases hFinite with ⟨k, hkTerminal⟩
  exact hNoTerminate k hkTerminal.1

/-- At every active stage the iteration records the Hessian of `f`, solves the
Newton equation, performs exact line search, and updates the iterate. -/
theorem step
    (A : LineSearchIteration n f) {k : ℕ} (hNotStopped : A.ε < ‖A.g k‖) :
    HasFDerivAt (∇ f) (A.G k) (A.x k) ∧
      A.G k (A.d k) = -A.g k ∧
      IsExactLineSearchStepOnNonnegativeRay f (A.x k) (A.d k) (A.α k) ∧
      A.x (k + 1) = A.x k + A.α k • A.d k :=
  ⟨A.hessian k hNotStopped, A.linearSystem k hNotStopped,
    A.exactLineSearch k hNotStopped, A.update k hNotStopped⟩

/-- At every active stage, exact line search and the recorded iterate update make the
objective value nonincreasing along the Newton run. -/
theorem objective_nonincreasing_step
    (A : LineSearchIteration n f) {k : ℕ} (hNotStopped : A.ε < ‖A.g k‖) :
    f (A (k + 1)) ≤ f (A k) := by
  have hMin :
      LineSearch.profile f (A.x k) (A.d k) (A.α k) ≤
        LineSearch.profile f (A.x k) (A.d k) 0 :=
    (A.exactLineSearch k hNotStopped).optimal (by simp)
  rw [LineSearch.profile_zero, LineSearch.profile_apply] at hMin
  simpa only [coe_apply, A.update k hNotStopped] using hMin

end LineSearchIteration

end Newton
