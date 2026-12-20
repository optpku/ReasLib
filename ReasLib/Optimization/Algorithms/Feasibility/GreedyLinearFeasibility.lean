/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.Group.PosPart

/-!
# Greedy row corrections for linear feasibility

The normalized row residual is the absolute affine violation divided by
the row's supremum norm. An admissible selector maximizes this residual
at every iterate. If the selected residual exceeds the supremum-norm
displacement to the coordinatewise positive part, the iteration subtracts
the selected row scaled by the signed residual over its squared supremum
norm. Otherwise it takes the coordinatewise positive part.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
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
