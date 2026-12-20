/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Applications.TotalVariation
public import ReasLib.Optimization.Proximal.Operators.SoftThresholding

/-!
# Dual proximal gradient for one-dimensional total variation

Each dual iterate `y` yields a primal point `Dᵀ y + d`, where `D` is the
one-dimensional difference operator and `d` is the data vector. The dual update
uses a step of size `1 / 4` and evaluates soft thresholding at `D x - 4 y`
with threshold `4 λ`.

The module defines the dual recursion from a prescribed initial point and proves
the formulas for its successor and the associated primal sequence.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

@[expose] public section

noncomputable section

section

variable (n : ℕ)

/-- The step-(a) primal point obtained by applying the adjoint one-dimensional
total-variation difference operator to a dual point and adding the datum. -/
def one_dimensional_total_variation_dpg_primal_point
    (d : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    EuclideanSpace ℝ (Fin n) :=
  (one_dimensional_total_variation_difference_operator n).adjoint y + d

/-- The defining equation for the one-dimensional total-variation DPG primal point. -/
@[simp] theorem one_dimensional_total_variation_dpg_primal_point_eq
    (d : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    one_dimensional_total_variation_dpg_primal_point n d y =
      (one_dimensional_total_variation_difference_operator n).adjoint y + d :=
  rfl

/-- The soft-thresholding dual update for one-dimensional total-variation DPG. -/
def one_dimensional_total_variation_dpg_dual_update
    (lam : PosReal)
    (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    EuclideanSpace ℝ (Fin (n - 1)) :=
  y - (1 / 4 : ℝ) • one_dimensional_total_variation_difference_operator n x +
    (1 / 4 : ℝ) •
      softThreshold (4 * (lam : ℝ))
        (one_dimensional_total_variation_difference_operator n x - (4 : ℝ) • y)

/-- The defining equation for the soft-thresholding dual update. -/
@[simp] theorem one_dimensional_total_variation_dpg_dual_update_eq
    (lam : PosReal)
    (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    one_dimensional_total_variation_dpg_dual_update n lam x y =
      y - (1 / 4 : ℝ) • one_dimensional_total_variation_difference_operator n x +
        (1 / 4 : ℝ) •
          softThreshold (4 * (lam : ℝ))
            (one_dimensional_total_variation_difference_operator n x - (4 : ℝ) • y) :=
  rfl

end

section

variable (n : ℕ)
variable (d : EuclideanSpace ℝ (Fin n))
variable (lam : PosReal)
variable (y0 : EuclideanSpace ℝ (Fin (n - 1)))

/-- The recursively generated dual iterates for the one-dimensional
total-variation DPG method, initialized at `y0`. -/
def one_dimensional_total_variation_dpg :
    ℕ → EuclideanSpace ℝ (Fin (n - 1))
  | 0 => y0
  | k + 1 =>
      let yk := one_dimensional_total_variation_dpg k
      let xk := one_dimensional_total_variation_dpg_primal_point n d yk
      one_dimensional_total_variation_dpg_dual_update n lam xk yk

/-- The primal iterates derived from the one-dimensional total-variation DPG dual sequence. -/
def one_dimensional_total_variation_dpg_x :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  fun k ↦ one_dimensional_total_variation_dpg_primal_point n d
    (one_dimensional_total_variation_dpg n d lam y0 k)

/-- The recursive dual sequence starts at its prescribed initial point. -/
@[simp] theorem one_dimensional_total_variation_dpg_zero :
    one_dimensional_total_variation_dpg n d lam y0 0 = y0 :=
  rfl

/-- Each primal iterate is the adjoint difference operator applied to its dual iterate plus the datum. -/
theorem one_dimensional_total_variation_dpg_x_eq (k : ℕ) :
    one_dimensional_total_variation_dpg_x n d lam y0 k =
      (one_dimensional_total_variation_difference_operator n).adjoint
        (one_dimensional_total_variation_dpg n d lam y0 k) + d :=
  rfl

/-- Each successor dual iterate is obtained from the preceding primal and dual iterates by the
soft-thresholding DPG update. -/
theorem one_dimensional_total_variation_dpg_succ (k : ℕ) :
    one_dimensional_total_variation_dpg n d lam y0 (k + 1) =
      one_dimensional_total_variation_dpg_dual_update n lam
        (one_dimensional_total_variation_dpg_x n d lam y0 k)
        (one_dimensional_total_variation_dpg n d lam y0 k) := by
  simp [one_dimensional_total_variation_dpg, one_dimensional_total_variation_dpg_x]

end

end
