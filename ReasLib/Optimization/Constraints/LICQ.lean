/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ActiveSet
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Linear independence constraint qualification

In a real Hilbert space, the linear independence constraint qualification at a point
requires the gradients of the selected active constraints to be linearly independent.
The module shows that this implies differentiability of each selected constraint at
the point. A regular point is the specialization in which the active indices are
exactly those with zero constraint value.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 9.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 8.
-/

public section

noncomputable section

namespace ConstraintQualification

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type v}

/-- The linear independence constraint qualification at `f` holds when the
gradients of the constraints indexed by `active f` are linearly independent. -/
def LicqAt (c : ι → H → ℝ) (active : H → Set ι) (f : H) : Prop :=
  LinearIndepOn ℝ (fun i ↦ gradient (c i) f) (active f)

/-- `LicqAt c active f` is exactly the linear independence of the active
constraint gradients at `f`. -/
theorem licqAt_iff (c : ι → H → ℝ) (active : H → Set ι) (f : H) :
    LicqAt c active f ↔
      LinearIndepOn ℝ (fun i ↦ gradient (c i) f) (active f) := Iff.rfl

/-- If LICQ holds at `f`, every constraint whose index belongs to `active f`
is differentiable at `f`. -/
theorem LicqAt.differentiableAt_of_mem
    {c : ι → H → ℝ} {active : H → Set ι} {f : H} {i : ι}
    (h : LicqAt c active f) (hi : i ∈ active f) : DifferentiableAt ℝ (c i) f := by
  by_contra hdiff
  exact ((licqAt_iff c active f).mp h).ne_zero hi
    (gradient_eq_zero_of_not_differentiableAt hdiff)

/-- A point `f` is regular for `c` when LICQ holds for the constraints with `c i f = 0`. -/
abbrev IsRegularPoint (c : ι → H → ℝ) (f : H) : Prop :=
  LicqAt c (ActiveSet.active c) f

/-- A point `f` is regular for `c` exactly when LICQ holds for the zero-level selector
`ActiveSet.active c`. -/
theorem isRegularPoint_iff_licqAt
    (c : ι → H → ℝ) (f : H) :
    IsRegularPoint c f ↔ LicqAt c (ActiveSet.active c) f := Iff.rfl

/-- A regular point is characterized by the linear independence of the active
constraint gradients at that point. -/
theorem isRegularPoint_iff (c : ι → H → ℝ) (f : H) :
    IsRegularPoint c f ↔
      LinearIndepOn ℝ (fun i ↦ gradient (c i) f) (ActiveSet.active c f) := Iff.rfl

end ConstraintQualification
