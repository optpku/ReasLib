/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Coordinate updates by maximal row residual

For a square family of affine rows, each step subtracts the chosen row's signed
residual divided by a fixed positive parameter from the coordinate with the
same index. The index may depend on the iteration and current point.
Admissibility requires the selected absolute residual to attain the maximum
over all rows at each iterate.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

namespace MaxRowResidualCoordinate

noncomputable section

variable {n : ℕ}

/-- Starting from `x0`, the sequence updates the selected coordinate by the negative
affine-row residual divided by the positive parameter `Lf1`. The selector is evaluated
at the current time and iterate. -/
def iterate
    (A : Fin n → (Fin n → ℝ)) (b : Fin n → ℝ) (Lf1 : Set.Ioi (0 : ℝ))
    (i : ℕ → (Fin n → ℝ) → Fin n) (x0 : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => x0
  | k + 1 =>
      let xk := iterate A b Lf1 i x0 k
      let ik := i k xk
      xk + Pi.single ik (- (dotProduct (A ik) xk + b ik) / (Lf1 : ℝ))

/-- A selector is admissible when its selected absolute affine-row residual is maximal
among all rows at every point of the trajectory it generates from `x0`. -/
def IsAdmissible
    (A : Fin n → (Fin n → ℝ)) (b : Fin n → ℝ) (Lf1 : Set.Ioi (0 : ℝ))
    (i : ℕ → (Fin n → ℝ) → Fin n) (x0 : Fin n → ℝ) : Prop :=
  ∀ k,
    let xk := iterate A b Lf1 i x0 k
    ∀ j : Fin n, |dotProduct (A j) xk + b j| ≤ |dotProduct (A (i k xk)) xk + b (i k xk)|

variable (A : Fin n → (Fin n → ℝ)) (b : Fin n → ℝ) (Lf1 : Set.Ioi (0 : ℝ))
  (i : ℕ → (Fin n → ℝ) → Fin n) (x0 : Fin n → ℝ)

/-- The iterate sequence starts at the prescribed initial point. -/
theorem iterate_zero :
    iterate A b Lf1 i x0 0 = x0 := rfl

/-- Each successor adds the single-coordinate displacement given by the negative
selected affine-row residual divided by the positive parameter. -/
theorem iterate_succ (k : ℕ) :
    iterate A b Lf1 i x0 (k + 1) =
      iterate A b Lf1 i x0 k + Pi.single (i k (iterate A b Lf1 i x0 k))
        (- (dotProduct (A (i k (iterate A b Lf1 i x0 k))) (iterate A b Lf1 i x0 k) +
          b (i k (iterate A b Lf1 i x0 k))) / (Lf1 : ℝ)) := rfl

/-- An admissible selector chooses an index whose absolute affine-row residual is at
least that of every competing row at each iterate. -/
theorem selected_index_maximizes
    (h : IsAdmissible A b Lf1 i x0) (k : ℕ) (j : Fin n) :
    |dotProduct (A j) (iterate A b Lf1 i x0 k) + b j| ≤
      |dotProduct (A (i k (iterate A b Lf1 i x0 k))) (iterate A b Lf1 i x0 k) +
        b (i k (iterate A b Lf1 i x0 k))| :=
  h k j

end

end MaxRowResidualCoordinate
