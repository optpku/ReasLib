/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Order.Minimizer
public import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.NormNum

/-!
# Affine transformations of extended-real minimizers

Multiplying an extended-real objective by a positive real number and adding a
finite real constant preserves its global minimizers. The module also treats
translation of a real-valued objective followed by coercion to the extended reals.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 10 and 14.
-/

@[expose] public section

universe u

variable {E : Type u}

/-- Multiplying an extended-real objective by a positive real scalar and adding a finite real
constant preserves its global minimizers on an arbitrary type. -/
lemma isMinOn_univ_iff_of_pos_mul_add_const
    {φ ψ : E → EReal} {z : E} {a c : ℝ} (ha : 0 < a)
    (hobj : ∀ x, φ x = (((a : ℝ) : EReal) * ψ x) + (c : EReal)) :
    IsMinOn φ Set.univ z ↔ IsMinOn ψ Set.univ z := by
  have hscale_pos : 0 < ((a : ℝ) : EReal) := by
    exact_mod_cast ha
  have hscale_top : ((a : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  have hscale_bot : ((a : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
  have hscale_zero : ((a : ℝ) : EReal) ≠ 0 := by
    exact_mod_cast ha.ne'
  rw [isMinOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro hz x
    -- Cancel the additive constant, then divide by the positive scale.
    have hzx := hz x
    rw [hobj z, hobj x] at hzx
    have hscaled :
        (((a : ℝ) : EReal) * ψ z) ≤ (((a : ℝ) : EReal) * ψ x) :=
      ((EReal.addLECancellable_coe c).add_le_add_iff_right).mp hzx
    have hdiv :
        ((((a : ℝ) : EReal) * ψ z) / ((a : ℝ) : EReal)) ≤
          ((((a : ℝ) : EReal) * ψ x) / ((a : ℝ) : EReal)) :=
      EReal.monotone_div_right_of_nonneg hscale_pos.le hscaled
    rw [mul_comm (((a : ℝ) : EReal)) (ψ z), mul_comm (((a : ℝ) : EReal)) (ψ x)] at hdiv
    rw [← EReal.mul_div_right, ← EReal.mul_div_right,
      EReal.div_mul_cancel hscale_bot hscale_top hscale_zero,
      EReal.div_mul_cancel hscale_bot hscale_top hscale_zero] at hdiv
    exact hdiv
  · intro hz x
    -- Multiply the minimizing inequality by the nonnegative scale and reinsert the constant.
    have hscaled :
        (((a : ℝ) : EReal) * ψ z) ≤ (((a : ℝ) : EReal) * ψ x) :=
      mul_le_mul_of_nonneg_left (hz x) hscale_pos.le
    have hshifted := ((EReal.addLECancellable_coe c).add_le_add_iff_right).mpr hscaled
    calc
      φ z = (((a : ℝ) : EReal) * ψ z) + (c : EReal) := hobj z
      _ ≤ (((a : ℝ) : EReal) * ψ x) + (c : EReal) := hshifted
      _ = φ x := (hobj x).symm

/-- Adding a finite real constant does not change global minimizers on
`Set.univ` after coercing to `EReal`. -/
lemma isMinOn_univ_ereal_add_const_iff {α : Type*} (f : α → ℝ) (c : ℝ) (x : α) :
    IsMinOn (fun t ↦ ((f t + c : ℝ) : EReal)) Set.univ x ↔
      IsMinOn (fun t ↦ ((f t : ℝ) : EReal)) Set.univ x := by
  rw [isMinOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro hx t
    -- Cancel the common constant by moving the `EReal` inequality back to `ℝ`.
    have hxt : ((f x + c : ℝ) : EReal) ≤ ((f t + c : ℝ) : EReal) := hx t
    have hxt' : f x + c ≤ f t + c := by
      exact_mod_cast hxt
    have hcancel : f x ≤ f t := (add_le_add_iff_right c).mp hxt'
    exact_mod_cast hcancel
  · intro hx t
    -- Reinsert the same constant after proving the real inequality.
    have hxt : ((f x : ℝ) : EReal) ≤ ((f t : ℝ) : EReal) := hx t
    have hxt' : f x ≤ f t := by
      exact_mod_cast hxt
    have hshift : f x + c ≤ f t + c := (add_le_add_iff_right c).mpr hxt'
    exact_mod_cast hshift
