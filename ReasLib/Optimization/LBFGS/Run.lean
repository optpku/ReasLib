/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LBFGS
public import ReasLib.Optimization.QuasiNewton.Secant
public import ReasLib.Optimization.LineSearch.Wolfe
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Limited-memory BFGS runs

A Euclidean L-BFGS run computes each active search direction using the latest
`min k m` secant pairs and takes a positive step satisfying the Wolfe conditions.
After the first step, the initial operator for the recursion is the identity
scaled by `(sᵀ y) / ‖y‖²` from the latest pair. The run laws give positive secant
curvature at active steps and ensure that the iterate and gradient stay fixed
once the gradient norm meets the stopping tolerance.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace LBFGS

variable {n : ℕ}

/-- The scaled identity matrix `((dotProduct s y) / ‖y‖ ^ 2) • 1` used as the initial matrix
`Hₖ⁽⁰⁾` in the L-BFGS two-loop recursion after the secant pair `(s, y)` has been formed. -/
def scalingMatrix (s y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  ((dotProduct s y) / ‖y‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- The ordered list of stored correction pairs used by the L-BFGS two-loop recursion at stage
`k`, keeping the last `min k m` pairs from oldest to newest. -/
def historyWindow {E : Type*} (s y : ℕ → E) (m k : ℕ) : List (CorrectionPair E) :=
  let len := Nat.min k m
  let start := k - len
  (List.range len).map fun i ↦
    let j := start + i
    { s := s j, y := y j }

/-- The matrix supplied to the L-BFGS two-loop recursion: at the initial stage it is the given
matrix `H0`, and at stage `k + 1` it is the scaled identity built from `(s k, y k)`. -/
def initialMatrix (H0 : Matrix (Fin n) (Fin n) ℝ) (s y : ℕ → EuclideanSpace ℝ (Fin n)) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => H0
  | k + 1 => scalingMatrix (s k) (y k)

/-- A recorded Euclidean L-BFGS run with a starting point, a symmetric positive-definite
initial matrix, bounded memory, and a positive gradient-norm tolerance. At each active stage the
direction comes from the two-loop recursion with the current matrix acting by
`Matrix.toEuclideanLin` and the newest correction pairs in chronological order. The positive
step size satisfies the Armijo and weak Wolfe inequalities. Each update records the iterate
displacement and gradient difference with positive secant curvature, so the next scaling
denominator is nonzero. If the stopping test holds, the run keeps its current iterate, and the
recorded gradient stays fixed by uniqueness. -/
structure RunData (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) where
  /-- The tolerance for the gradient-norm stopping test. -/
  ε : ℝ
  /-- The prescribed starting point. -/
  x0 : EuclideanSpace ℝ (Fin n)
  /-- The positive-definite matrix supplied to the two-loop recursion at index zero. -/
  H0 : Matrix (Fin n) (Fin n) ℝ
  /-- The maximum number of stored correction pairs. -/
  m : ℕ
  /-- The iterate sequence. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- The sequence of gradients at the iterates. -/
  g : ℕ → EuclideanSpace ℝ (Fin n)
  /-- The search direction sequence. -/
  d : ℕ → EuclideanSpace ℝ (Fin n)
  /-- The step size sequence. -/
  α : ℕ → ℝ
  /-- The sequence of iterate displacements. -/
  s : ℕ → EuclideanSpace ℝ (Fin n)
  /-- The sequence of gradient differences. -/
  y : ℕ → EuclideanSpace ℝ (Fin n)
  /-- The Armijo parameter in the Wolfe–Powell rule. -/
  rho : ℝ
  /-- The curvature parameter in the Wolfe–Powell rule. -/
  sigma : ℝ
  /-- The line-search parameters satisfy the Wolfe–Powell bounds. -/
  wolfeParameters : WolfePowellParameters rho sigma
  /-- The stopping tolerance is strictly positive. -/
  epsilon_pos : 0 < ε
  /-- The iterate at index zero is the prescribed starting point. -/
  x_zero : x 0 = x0
  /-- The matrix supplied at index zero is positive definite. -/
  H0_posDef : H0.PosDef
  /-- Each recorded gradient is the gradient of the objective at its iterate. -/
  hasGradientAt : ∀ k : ℕ, HasGradientAt f (g k) (x k)
  /-- At an active stage the direction is the negative two-loop result with the stage matrix
  and the bounded chronological history. -/
  direction_eq :
    ∀ k : ℕ, ε < ‖g k‖ →
      d k =
        -LBFGS.twoLoop
          (LBFGS.initialMatrix H0 s y k).toEuclideanLin
          (g k)
          (LBFGS.historyWindow s y m k)
  /-- The step size is positive at every active stage. -/
  stepSize_pos :
    ∀ k : ℕ, ε < ‖g k‖ → 0 < α k
  /-- At an active stage the next iterate adds the scaled direction to the current iterate. -/
  update :
    ∀ k : ℕ, ε < ‖g k‖ → x (k + 1) = x k + α k • d k
  /-- At an active stage the objective at the trial point satisfies the Armijo inequality. -/
  armijo :
    ∀ k : ℕ, ε < ‖g k‖ →
      f (x k + α k • d k) ≤ f (x k) + rho * α k * inner ℝ (g k) (d k)
  /-- At an active stage the gradient at the next iterate satisfies the weak Wolfe inequality. -/
  curvature :
    ∀ k : ℕ, ε < ‖g k‖ →
      sigma * inner ℝ (g k) (d k) ≤ inner ℝ (g (k + 1)) (d k)
  /-- If the stopping test holds, the next iterate equals the current iterate. -/
  stationaryContinuation :
    ∀ k : ℕ, ‖g k‖ ≤ ε → x (k + 1) = x k
  /-- At an active stage the recorded displacement equals the change in iterates. -/
  step_eq :
    ∀ k : ℕ, ε < ‖g k‖ → s k = x (k + 1) - x k
  /-- At an active stage the recorded gradient difference equals the change in gradients. -/
  gradientDifference_eq :
    ∀ k : ℕ, ε < ‖g k‖ → y k = g (k + 1) - g k
  /-- The secant pair has strictly positive curvature at every active stage. -/
  curvatureCondition :
    ∀ k : ℕ, ε < ‖g k‖ → satisfiesCurvatureCondition (s k) (y k)

end LBFGS

/-- A Euclidean L-BFGS method records the iterates, their gradients, and the
bounded-memory updates with Wolfe–Powell step sizes and stationary continuation. -/
def LBFGSMethod (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Type :=
  LBFGS.RunData n f

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Regard the supplied data and laws as an L-BFGS method with the same iterates. -/
def LBFGS.RunData.toMethod (data : LBFGS.RunData n f) : LBFGSMethod n f :=
  data

namespace LBFGSMethod

/-- Construct an L-BFGS method from the supplied sequences, line-search parameters,
initial conditions, and active-step and stationary-continuation laws. -/
def mk
    (ε : ℝ)
    (x0 : EuclideanSpace ℝ (Fin n))
    (H0 : Matrix (Fin n) (Fin n) ℝ)
    (m : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (g : ℕ → EuclideanSpace ℝ (Fin n))
    (d : ℕ → EuclideanSpace ℝ (Fin n))
    (α : ℕ → ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin n))
    (rho : ℝ)
    (sigma : ℝ)
    (wolfeParameters : WolfePowellParameters rho sigma)
    (epsilon_pos : 0 < ε)
    (x_zero : x 0 = x0)
    (H0_posDef : H0.PosDef)
    (hasGradientAt : ∀ k : ℕ, HasGradientAt f (g k) (x k))
    (direction_eq : ∀ k : ℕ, ε < ‖g k‖ →
      d k =
        -LBFGS.twoLoop
          (LBFGS.initialMatrix H0 s y k).toEuclideanLin
          (g k)
          (LBFGS.historyWindow s y m k))
    (stepSize_pos : ∀ k : ℕ, ε < ‖g k‖ → 0 < α k)
    (update : ∀ k : ℕ, ε < ‖g k‖ → x (k + 1) = x k + α k • d k)
    (armijo : ∀ k : ℕ, ε < ‖g k‖ →
      f (x k + α k • d k) ≤ f (x k) + rho * α k * inner ℝ (g k) (d k))
    (curvature : ∀ k : ℕ, ε < ‖g k‖ →
      sigma * inner ℝ (g k) (d k) ≤ inner ℝ (g (k + 1)) (d k))
    (stationaryContinuation : ∀ k : ℕ, ‖g k‖ ≤ ε → x (k + 1) = x k)
    (step_eq : ∀ k : ℕ, ε < ‖g k‖ → s k = x (k + 1) - x k)
    (gradientDifference_eq : ∀ k : ℕ, ε < ‖g k‖ → y k = g (k + 1) - g k)
    (curvatureCondition : ∀ k : ℕ, ε < ‖g k‖ → satisfiesCurvatureCondition (s k) (y k))
    : LBFGSMethod n f :=
  (LBFGS.RunData.mk ε x0 H0 m x g d α s y rho sigma wolfeParameters epsilon_pos x_zero
    H0_posDef hasGradientAt direction_eq stepSize_pos update armijo curvature
    stationaryContinuation step_eq gradientDifference_eq curvatureCondition).toMethod

/-- The tolerance for the gradient-norm stopping test. -/
def ε (A : LBFGSMethod n f) : ℝ :=
  LBFGS.RunData.ε A

/-- The prescribed starting point. -/
def x0 (A : LBFGSMethod n f) : EuclideanSpace ℝ (Fin n) :=
  LBFGS.RunData.x0 A

/-- The positive-definite matrix supplied to the two-loop recursion at index zero. -/
def H0 (A : LBFGSMethod n f) : Matrix (Fin n) (Fin n) ℝ :=
  LBFGS.RunData.H0 A

/-- The maximum number of stored correction pairs. -/
def m (A : LBFGSMethod n f) : ℕ :=
  LBFGS.RunData.m A

/-- The iterate sequence. -/
def x (A : LBFGSMethod n f) : ℕ → EuclideanSpace ℝ (Fin n) :=
  LBFGS.RunData.x A

/-- The sequence of gradients at the iterates. -/
def g (A : LBFGSMethod n f) : ℕ → EuclideanSpace ℝ (Fin n) :=
  LBFGS.RunData.g A

/-- The search direction sequence. -/
def d (A : LBFGSMethod n f) : ℕ → EuclideanSpace ℝ (Fin n) :=
  LBFGS.RunData.d A

/-- The step size sequence. -/
def α (A : LBFGSMethod n f) : ℕ → ℝ :=
  LBFGS.RunData.α A

/-- The sequence of iterate displacements. -/
def s (A : LBFGSMethod n f) : ℕ → EuclideanSpace ℝ (Fin n) :=
  LBFGS.RunData.s A

/-- The sequence of gradient differences. -/
def y (A : LBFGSMethod n f) : ℕ → EuclideanSpace ℝ (Fin n) :=
  LBFGS.RunData.y A

/-- The Armijo parameter in the Wolfe–Powell rule. -/
def rho (A : LBFGSMethod n f) : ℝ :=
  LBFGS.RunData.rho A

/-- The curvature parameter in the Wolfe–Powell rule. -/
def sigma (A : LBFGSMethod n f) : ℝ :=
  LBFGS.RunData.sigma A

/-- The line-search parameters satisfy the Wolfe–Powell bounds. -/
theorem wolfeParameters (A : LBFGSMethod n f) : WolfePowellParameters A.rho A.sigma :=
  LBFGS.RunData.wolfeParameters A

/-- The stopping tolerance is strictly positive. -/
theorem epsilon_pos (A : LBFGSMethod n f) : 0 < A.ε :=
  LBFGS.RunData.epsilon_pos A

/-- The iterate at index zero is the prescribed starting point. -/
theorem x_zero (A : LBFGSMethod n f) : A.x 0 = A.x0 :=
  LBFGS.RunData.x_zero A

/-- The matrix supplied at index zero is positive definite. -/
theorem H0_posDef (A : LBFGSMethod n f) : A.H0.PosDef :=
  LBFGS.RunData.H0_posDef A

/-- Each recorded gradient is the gradient of the objective at its iterate. -/
theorem hasGradientAt (A : LBFGSMethod n f) : ∀ k : ℕ, HasGradientAt f (A.g k) (A.x k) :=
  LBFGS.RunData.hasGradientAt A

/-- At an active stage the direction is the negative two-loop result with the stage matrix
and the bounded chronological history. -/
theorem direction_eq (A : LBFGSMethod n f) (k : ℕ)
    (hNotStopped : A.ε < ‖A.g k‖) :
    A.d k =
      -LBFGS.twoLoop
        (LBFGS.initialMatrix A.H0 A.s A.y k).toEuclideanLin
        (A.g k)
        (LBFGS.historyWindow A.s A.y A.m k) :=
  LBFGS.RunData.direction_eq A k hNotStopped

/-- The step size is positive at every active stage. -/
theorem stepSize_pos (A : LBFGSMethod n f) (k : ℕ)
    (hNotStopped : A.ε < ‖A.g k‖) :
    0 < A.α k :=
  LBFGS.RunData.stepSize_pos A k hNotStopped

/-- At an active stage the next iterate adds the scaled direction to the current iterate. -/
theorem update (A : LBFGSMethod n f) (k : ℕ)
    (hNotStopped : A.ε < ‖A.g k‖) :
    A.x (k + 1) = A.x k + A.α k • A.d k :=
  LBFGS.RunData.update A k hNotStopped

/-- At an active stage the objective at the trial point satisfies the Armijo inequality. -/
theorem armijo (A : LBFGSMethod n f) (k : ℕ)
    (hNotStopped : A.ε < ‖A.g k‖) :
    f (A.x k + A.α k • A.d k) ≤ f (A.x k) + A.rho * A.α k * inner ℝ (A.g k) (A.d k) :=
  LBFGS.RunData.armijo A k hNotStopped

/-- At an active stage the gradient at the next iterate satisfies the weak Wolfe inequality. -/
theorem curvature (A : LBFGSMethod n f) (k : ℕ)
    (hNotStopped : A.ε < ‖A.g k‖) :
    A.sigma * inner ℝ (A.g k) (A.d k) ≤ inner ℝ (A.g (k + 1)) (A.d k) :=
  LBFGS.RunData.curvature A k hNotStopped

/-- If the stopping test holds, the next iterate equals the current iterate. -/
theorem stationaryContinuation (A : LBFGSMethod n f) (k : ℕ)
    (hk : ‖A.g k‖ ≤ A.ε) :
    A.x (k + 1) = A.x k :=
  LBFGS.RunData.stationaryContinuation A k hk

/-- At an active stage the recorded displacement equals the change in iterates. -/
theorem step_eq (A : LBFGSMethod n f) (k : ℕ)
    (hNotStopped : A.ε < ‖A.g k‖) :
    A.s k = A.x (k + 1) - A.x k :=
  LBFGS.RunData.step_eq A k hNotStopped

/-- At an active stage the recorded gradient difference equals the change in gradients. -/
theorem gradientDifference_eq (A : LBFGSMethod n f) (k : ℕ)
    (hNotStopped : A.ε < ‖A.g k‖) :
    A.y k = A.g (k + 1) - A.g k :=
  LBFGS.RunData.gradientDifference_eq A k hNotStopped

/-- The secant pair has strictly positive curvature at every active stage. -/
theorem curvatureCondition (A : LBFGSMethod n f) (k : ℕ)
    (hNotStopped : A.ε < ‖A.g k‖) :
    satisfiesCurvatureCondition (A.s k) (A.y k) :=
  LBFGS.RunData.curvatureCondition A k hNotStopped

/-- An L-BFGS method can be used as its iterate sequence. -/
instance instCoeFun : CoeFun (LBFGSMethod n f) (fun _ ↦ ℕ → EuclideanSpace ℝ (Fin n)) where
  coe := LBFGSMethod.x

end LBFGSMethod

/-- The stopping condition in the L-BFGS algorithm is `‖g k‖ ≤ ε`. -/
def LBFGSMethod.terminatedAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : LBFGSMethod n f) (k : ℕ) : Prop :=
  ‖A.g k‖ ≤ A.ε

/-- After the stopping test `‖g k‖ ≤ ε` is reached, the next iterate stays equal to the current
iterate. -/
theorem LBFGSMethod.x_eq_succ_of_terminatedAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : LBFGSMethod n f) {k : ℕ} (hk : A.terminatedAt k) :
    A.x (k + 1) = A.x k :=
  A.stationaryContinuation k hk

/-- After termination, the recorded gradient also stays equal at the next stage. This is derived
from iterate constancy and uniqueness of the gradient. -/
theorem LBFGSMethod.g_eq_succ_of_terminatedAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : LBFGSMethod n f) {k : ℕ} (hk : A.terminatedAt k) :
    A.g (k + 1) = A.g k := by
  have hx : A.x (k + 1) = A.x k := A.x_eq_succ_of_terminatedAt hk
  have hNext : HasGradientAt f (A.g (k + 1)) (A.x k) := by
    simpa [hx] using A.hasGradientAt (k + 1)
  exact hNext.unique (A.hasGradientAt k)

/-- The explicit gradient data in an L-BFGS method agrees with the canonical gradient of `f`
at every iterate. -/
theorem LBFGSMethod.gradient_eq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : LBFGSMethod n f) (k : ℕ) :
    gradient f (A.x k) = A.g k := by
  simpa using (A.hasGradientAt k).gradient

/-- The initial matrix of an L-BFGS method is symmetric because it is positive definite. -/
theorem LBFGSMethod.H0_isSymm {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : LBFGSMethod n f) :
    A.H0.IsSymm := by
  simpa using A.H0_posDef.isHermitian

/-- The recorded secant pair at a nonterminal stage has positive curvature. -/
theorem LBFGSMethod.secant_curvature_pos {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : LBFGSMethod n f) {k : ℕ} (hNotStopped : A.ε < ‖A.g k‖) :
    0 < dotProduct (A.s k) (A.y k) := by
  exact satisfiesCurvatureCondition_iff_dotProduct_pos.mp (A.curvatureCondition k hNotStopped)

/-- The denominator in the L-BFGS scaling matrix is nonzero at every nonterminal stage. -/
theorem LBFGSMethod.scalingDenom_ne_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : LBFGSMethod n f) {k : ℕ} (hNotStopped : A.ε < ‖A.g k‖) :
    ‖A.y k‖ ^ 2 ≠ 0 := by
  have hy_ne : A.y k ≠ 0 := by
    intro hy
    have hcurv := A.secant_curvature_pos hNotStopped
    change 0 < dotProduct (A.s k).ofLp (A.y k).ofLp at hcurv
    rw [hy, WithLp.ofLp_zero, dotProduct_zero] at hcurv
    exact (lt_irrefl 0) hcurv
  exact pow_ne_zero 2 <| norm_ne_zero_iff.mpr hy_ne

/-- At every nonterminal stage, an L-BFGS method computes the direction by the concrete
two-loop recursion on the last `min k m` stored pairs, chooses a positive Wolfe step size,
updates the iterate, records the secant data `s k` and `y k`, and has positive
curvature with `‖y k‖ ^ 2 ≠ 0` for the next scaled-identity matrix. -/
theorem LBFGSMethod.stepSpec {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : LBFGSMethod n f) {k : ℕ} (hNotStopped : A.ε < ‖A.g k‖) :
    A.d k =
        -LBFGS.twoLoop
          (LBFGS.initialMatrix A.H0 A.s A.y k).toEuclideanLin
          (A.g k)
          (LBFGS.historyWindow A.s A.y A.m k) ∧
      0 < A.α k ∧
      A.x (k + 1) = A.x k + A.α k • A.d k ∧
      f (A.x k + A.α k • A.d k) ≤
        f (A.x k) + A.rho * A.α k * inner ℝ (A.g k) (A.d k) ∧
      A.sigma * inner ℝ (A.g k) (A.d k) ≤ inner ℝ (A.g (k + 1)) (A.d k) ∧
      A.s k = A.x (k + 1) - A.x k ∧
      A.y k = A.g (k + 1) - A.g k ∧
      0 < dotProduct (A.s k) (A.y k) ∧
      ‖A.y k‖ ^ 2 ≠ 0 := by
  exact ⟨A.direction_eq k hNotStopped, A.stepSize_pos k hNotStopped, A.update k hNotStopped,
    A.armijo k hNotStopped, A.curvature k hNotStopped, A.step_eq k hNotStopped,
    A.gradientDifference_eq k hNotStopped, A.secant_curvature_pos hNotStopped,
    A.scalingDenom_ne_zero hNotStopped⟩

end

end
