/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.Group.PosPart

/-! # Historical supremum-norm row formula

This raw formula is preserved as its source definition. It is not the Euclidean
projection algorithm: on the feasible row `(1,1) · x = 1` it cycles between zero
and one, as proved in `test/GreedyLinearFeasibilityCounterexample.lean`.
For the norm-correct method and its convergence theorem, use
`EuclideanGreedyLinearFeasibility.iterate` and `iterate_tendsto_feasible`.
-/

namespace GreedyLinearFeasibility

noncomputable section

variable {m n : ℕ}

/-- The normalized absolute violation of the affine row `a j` at `x`, divided by the
supremum norm of that row. -/
@[expose] public def normalizedRowResidual
    (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin m) : ℝ :=
  |dotProduct (a j) x - b j| / ‖a j‖

/-- The normalized row residual evaluates to the absolute affine-row violation divided
by the supremum norm of the row. -/
@[simp] public theorem normalizedRowResidual_eq
    (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin m) :
    normalizedRowResidual a b x j = |dotProduct (a j) x - b j| / ‖a j‖ := by
  rfl

/-- The sequence starting at `x0` that applies the algebraic selected-row correction when
its normalized residual strictly exceeds the supremum norm of `xk - xk⁺`, and otherwise
applies the coordinatewise positive part. The selector is evaluated at each current iterate. -/
@[expose] public def iterate
    (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (i : ℕ → (Fin n → ℝ) → Fin m) (x0 : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => x0
  | k + 1 =>
      let xk := iterate a b i x0 k
      let ik := i k xk
      if normalizedRowResidual a b xk ik > ‖xk - xk⁺‖ then
        xk - ((dotProduct (a ik) xk - b ik) / ‖a ik‖ ^ (2 : ℕ)) • a ik
      else
        xk⁺

/-- A selector is admissible when its selected row has maximal normalized residual at
every point of the trajectory it generates from `x0`. -/
@[expose] public def IsAdmissible
    (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (i : ℕ → (Fin n → ℝ) → Fin m) (x0 : Fin n → ℝ) : Prop :=
  ∀ k,
    let xk := iterate a b i x0 k
    ∀ j : Fin m,
      normalizedRowResidual a b xk j ≤ normalizedRowResidual a b xk (i k xk)

variable (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
  (i : ℕ → (Fin n → ℝ) → Fin m) (x0 : Fin n → ℝ)

/-- The sequence starts at the prescribed initial point. -/
public theorem iterate_zero :
    iterate a b i x0 0 = x0 := by
  rfl

/-- Each successor iterate is the selected-row correction if its normalized residual
strictly exceeds the supremum norm of the positive-part displacement, and is the
coordinatewise positive part otherwise. -/
public theorem iterate_succ (k : ℕ) :
    iterate a b i x0 (k + 1) =
      if normalizedRowResidual a b (iterate a b i x0 k) (i k (iterate a b i x0 k)) >
          ‖iterate a b i x0 k - (iterate a b i x0 k)⁺‖ then
        iterate a b i x0 k -
          ((dotProduct (a (i k (iterate a b i x0 k))) (iterate a b i x0 k) -
              b (i k (iterate a b i x0 k))) /
              ‖a (i k (iterate a b i x0 k))‖ ^ (2 : ℕ)) •
            a (i k (iterate a b i x0 k))
      else
        (iterate a b i x0 k)⁺ := by
  rfl

/-- An admissible selector chooses a row whose normalized residual is at least that of
every competing row at each iterate. -/
public theorem selected_row_maximizes
    (h : IsAdmissible a b i x0) (k : ℕ) (j : Fin m) :
    normalizedRowResidual a b (iterate a b i x0 k) j ≤
      normalizedRowResidual a b (iterate a b i x0 k) (i k (iterate a b i x0 k)) := by
  simpa [IsAdmissible] using h k j

end

end GreedyLinearFeasibility
