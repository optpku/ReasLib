/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Inv
public import ReasLib.Analysis.Convex.Sublinear

/-!
# Sublinearity of the norm

The norm on a real seminormed space is sublinear as an extended-real-valued function,
by positive homogeneity and the triangle inequality. On a nontrivial real normed
space, doubling a nonzero vector quadruples its squared norm, so the squared norm
fails positive homogeneity and hence sublinearity.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapter 10.
-/

public section

universe u

namespace ERealFunction

/-- The norm of a real seminormed space, viewed as an extended-real-valued function, is
sublinear by positive homogeneity and the triangle inequality. -/
theorem sublinear_norm {H : Type u} [SeminormedAddCommGroup H] [NormedSpace ℝ H] :
    Sublinear (fun x : H ↦ (‖x‖ : EReal)) := by
  constructor
  · intro x a ha
    change (‖a • x‖ : EReal) = a • (‖x‖ : EReal)
    rw [EReal.real_smul_def, norm_smul, Real.norm_of_nonneg ha.le, EReal.coe_mul]
  · intro x y _ _
    change (‖x + y‖ : EReal) ≤ (‖x‖ : EReal) + (‖y‖ : EReal)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact norm_add_le x y

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [Nontrivial H]

/-- The extended-real-valued squared norm fails positive homogeneity on a nontrivial real
normed space, since doubling a nonzero vector quadruples its squared norm. -/
theorem not_positivelyHomogeneous_norm_sq :
    ¬ PositivelyHomogeneous (fun x : H ↦ (‖x‖ ^ 2 : EReal)) := by
  intro hsq
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hscaleE : (‖(2 : ℝ) • x‖ : EReal) ^ 2 = (2 : ℝ) • (‖x‖ : EReal) ^ 2 :=
    hsq.map_smul_of_pos (show 0 < (2 : ℝ) by norm_num) x
  rw [EReal.real_smul_def, ← EReal.coe_pow, ← EReal.coe_pow, ← EReal.coe_mul] at hscaleE
  have hscale : ‖(2 : ℝ) • x‖ ^ 2 = (2 : ℝ) * ‖x‖ ^ 2 :=
    EReal.coe_injective hscaleE
  have hquad : ‖(2 : ℝ) • x‖ ^ 2 = (4 : ℝ) * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hnorm : ‖x‖ = 0 := by
    nlinarith [hscale, hquad]
  exact hx (norm_eq_zero.mp hnorm)

/-- The extended-real-valued squared norm fails sublinearity on a nontrivial real normed
space because it fails positive homogeneity. -/
theorem not_sublinear_norm_sq :
    ¬ Sublinear (fun x : H ↦ (‖x‖ ^ 2 : EReal)) :=
  fun hsub ↦ not_positivelyHomogeneous_norm_sq hsub.positivelyHomogeneous

end ERealFunction
