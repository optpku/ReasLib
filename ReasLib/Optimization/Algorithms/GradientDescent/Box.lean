/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.BoxProjection
public import ReasLib.Optimization.Algorithms.GradientDescent.Projected

/-!
# Projected gradient descent on a box

A step subtracts the scaled gradient and clamps each coordinate to its
prescribed interval. The box trajectory starts at index one and stays
feasible from a feasible initial point. Shifting the index by one identifies
it with the general projected-gradient iteration using the corresponding
shifted step sizes.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 11.
-/

@[expose] public section

noncomputable section

namespace GradientProjection

open EuclideanSpace (closedBox projectBox projectBox_mem_closedBox)

variable {ι : Type*} [Fintype ι]
variable (objective : EuclideanSpace ℝ ι → ℝ)
  (lowerBound upperBound : EuclideanSpace ℝ ι)
  (h_bounds : ∀ i, lowerBound i ≤ upperBound i)

/-- One box-constrained gradient step subtracts the scaled gradient and projects the resulting
point onto the box with the given ordered bounds. -/
def boxStep (α : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  projectBox lowerBound upperBound h_bounds (x - α • gradient objective x)

/-- The box-constrained gradient step is coordinatewise projection of
`x - α • gradient objective x`. -/
theorem boxStep_eq (α : ℝ) (x : EuclideanSpace ℝ ι) :
    boxStep objective lowerBound upperBound h_bounds α x =
      projectBox lowerBound upperBound h_bounds (x - α • gradient objective x) := rfl

/-- The box-projected gradient iterates start at `initialPoint` at indices zero and one.
For each index `k ≥ 1`, the next iterate takes a box-projected gradient step of size
`stepSize k`. -/
def boxIterates (objective : EuclideanSpace ℝ ι → ℝ)
    (lowerBound upperBound : EuclideanSpace ℝ ι) (h_bounds : ∀ i, lowerBound i ≤ upperBound i)
    (initialPoint : EuclideanSpace ℝ ι) (stepSize : ℕ → ℝ) : ℕ → EuclideanSpace ℝ ι
  | 0 => initialPoint
  | 1 => initialPoint
  | k + 2 =>
      boxStep objective lowerBound upperBound h_bounds (stepSize (k + 1))
        (boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize (k + 1))

/-- The iterate at index one is the prescribed initial point. -/
theorem boxIterates_one (initialPoint : EuclideanSpace ℝ ι) (stepSize : ℕ → ℝ) :
    boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize 1 =
      initialPoint := rfl

/-- If the initial point belongs to the box, the iterate at index one belongs to it as well. -/
theorem boxIterates_one_mem_closedBox
    (initialPoint : EuclideanSpace ℝ ι) (stepSize : ℕ → ℝ)
    (h_initial : initialPoint ∈ closedBox lowerBound upperBound) :
    boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize 1 ∈
      closedBox lowerBound upperBound := by
  simpa only [boxIterates_one] using h_initial

/-- At each positive index `k`, the next iterate is a box-projected gradient step from the
current iterate with step size `stepSize k`. -/
theorem boxIterates_succ (initialPoint : EuclideanSpace ℝ ι) (stepSize : ℕ → ℝ)
    (k : ℕ) (hk : 1 ≤ k) :
    boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize (k + 1) =
      boxStep objective lowerBound upperBound h_bounds (stepSize k)
        (boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize k) := by
  cases k with
  | zero => cases Nat.not_succ_le_zero 0 hk
  | succ j => rw [boxIterates]

/-- At each positive index, the next iterate projects the current iterate minus its scaled
gradient onto the closed box. -/
theorem boxIterates_succ_eq_projectBox
    (initialPoint : EuclideanSpace ℝ ι) (stepSize : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize (k + 1) =
      projectBox lowerBound upperBound h_bounds
        (boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize k -
          stepSize k • gradient objective
            (boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize k)) := by
  rw [boxIterates_succ objective lowerBound upperBound h_bounds initialPoint stepSize k hk,
    boxStep_eq]

/-- With a feasible initial point, all iterates of positive index lie in the closed box. -/
theorem boxIterates_mem_closedBox
    (initialPoint : EuclideanSpace ℝ ι) (stepSize : ℕ → ℝ)
    (h_initial : initialPoint ∈ closedBox lowerBound upperBound) (k : ℕ) (hk : 1 ≤ k) :
    boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize k ∈
      closedBox lowerBound upperBound := by
  rcases k with _ | k
  · cases Nat.not_succ_le_zero 0 hk
  rcases k with _ | k
  · exact boxIterates_one_mem_closedBox objective lowerBound upperBound h_bounds
      initialPoint stepSize h_initial
  · rw [boxIterates_succ_eq_projectBox objective lowerBound upperBound h_bounds
      initialPoint stepSize (k + 1) (Nat.succ_le_succ (Nat.zero_le k))]
    exact projectBox_mem_closedBox lowerBound upperBound h_bounds _

/-- The box iterate at index `j + 1` equals the generic projected-gradient iterate at index
`j` for the box projection and the step sizes shifted by one. -/
theorem boxIterates_eq_iterates (initialPoint : EuclideanSpace ℝ ι) (stepSize : ℕ → ℝ)
    (j : ℕ) :
    boxIterates objective lowerBound upperBound h_bounds initialPoint stepSize (j + 1) =
      iterates (projectBox lowerBound upperBound h_bounds) objective
        (fun k ↦ stepSize (k + 1)) initialPoint j := by
  induction j with
  | zero => rw [boxIterates_one, iterates_zero]
  | succ j ih =>
      rw [boxIterates_succ_eq_projectBox objective lowerBound upperBound h_bounds
        initialPoint stepSize (j + 1) (Nat.succ_le_succ (Nat.zero_le j)),
        iterates_succ (projectBox lowerBound upperBound h_bounds) objective
          (fun k ↦ stepSize (k + 1)) initialPoint j,
        update_eq_projector_sub_smul_gradient, ih]

end GradientProjection
