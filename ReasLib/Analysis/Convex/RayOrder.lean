/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
-/

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

/-!
# Order along affine rays

A function is antitone along the lines in a fixed direction exactly when each
nonnegative step in that direction weakly decreases its value. For real-valued
functions this is equivalent to nonpositive forward difference quotients.

Antitonicity in both opposite directions gives constancy along the lines. For
real-valued functions, upper bounds with opposite slopes instead give an affine
formula along each line.
-/

public section

namespace Function

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The affine parameter functions in direction y are antitone at every base point if and
only if each nonnegative step in direction y weakly decreases the function value. -/
theorem ray_antitone_iff_forward_le {α : Type*} [Preorder α] {f : E → α} {y : E} :
    (∀ x : E, Antitone (fun t : ℝ => f (x + t • y))) ↔
      ∀ x : E, ∀ t : ℝ, 0 ≤ t → f (x + t • y) ≤ f x := by
  constructor
  · intro h x t ht
    simpa using h x (a := 0) (b := t) ht
  · intro h x s t hst
    have hstep := h (x + s • y) (t - s) (sub_nonneg.mpr hst)
    have hshift : x + s • y + (t - s) • y = x + t • y := by
      rw [add_assoc, ← add_smul, add_comm s, sub_add_cancel]
    simpa only [hshift] using hstep

/-- For a real-valued function, the affine parameter functions in direction y are antitone
at every base point if and only if all positive-step difference quotients are nonpositive. -/
theorem ray_antitone_iff_diffQuotient_nonpos {f : E → ℝ} {y : E} :
    (∀ x : E, Antitone (fun t : ℝ => f (x + t • y))) ↔
      ∀ x : E, ∀ t : ℝ, 0 < t → (f (x + t • y) - f x) / t ≤ 0 := by
  rw [ray_antitone_iff_forward_le]
  constructor
  · intro h x t ht
    exact (div_le_iff₀ ht).2 (by simpa using sub_nonpos.mpr (h x t ht.le))
  · intro h x t ht
    rcases eq_or_lt_of_le ht with hzero | hpos
    · simp [← hzero]
    · exact sub_nonpos.mp (by simpa using (div_le_iff₀ hpos).1 (h x t hpos))

/-- Antitone on the reverse ray yields monotone on the forward ray. -/
lemma ray_monotone_of_antitone_neg {α : Type*} [Preorder α] {f : E → α} {y : E} :
    (∀ x : E, Antitone (fun t : ℝ => f (x + t • (-y)))) →
      ∀ x : E, Monotone (fun t : ℝ => f (x + t • y)) := by
  intro h x s t hst
  have hanti := h x
  have hle :
      f (x + (-s) • (-y)) ≤ f (x + (-t) • (-y)) :=
    hanti (a := -t) (b := -s) (by simpa using (neg_le_neg hst))
  simpa [smul_neg, neg_smul, neg_neg] using hle

/-- Constancy along rays is equivalent to antitone behavior for `y` and `-y`. -/
lemma ray_const_iff_antitone_antitone_neg {α : Type*} [PartialOrder α] {f : E → α} {y : E} :
    (∀ x : E, ∀ s t : ℝ, f (x + s • y) = f (x + t • y)) ↔
      (∀ x : E, Antitone (fun t : ℝ => f (x + t • y))) ∧
        (∀ x : E, Antitone (fun t : ℝ => f (x + t • (-y)))) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro x s t _
      simpa using (le_of_eq (h x t s))
    · intro x s t _
      have hEq : f (x + s • (-y)) = f (x + t • (-y)) := by
        have h' := h x (-s) (-t)
        simpa [smul_neg, neg_smul, neg_neg] using h'
      simpa using (le_of_eq hEq.symm)
  · intro h
    rcases h with ⟨hanti, hanti_neg⟩
    have hmono :
        ∀ x : E, Monotone (fun t : ℝ => f (x + t • y)) :=
      ray_monotone_of_antitone_neg (f := f) (y := y) hanti_neg
    intro x s t
    cases le_total s t with
    | inl hst =>
        have hle1 : f (x + t • y) ≤ f (x + s • y) := hanti x hst
        have hle2 : f (x + s • y) ≤ f (x + t • y) := hmono x hst
        exact le_antisymm hle2 hle1
    | inr hts =>
        have hle1 : f (x + s • y) ≤ f (x + t • y) := hanti x hts
        have hle2 : f (x + t • y) ≤ f (x + s • y) := hmono x hts
        exact le_antisymm hle1 hle2

/-- Opposite upper bounds with slopes `v` and `-v` force a real-valued function to be
affine with slope `v` on every line in direction `y`. -/
lemma ray_eq_of_two_sided_le {f : E → ℝ} {y : E} {v : ℝ}
    (hpos : ∀ x : E, ∀ t : ℝ, 0 ≤ t → f (x + t • y) ≤ f x + t * v)
    (hneg : ∀ x : E, ∀ t : ℝ, 0 ≤ t → f (x + t • (-y)) ≤ f x + t * (-v)) :
    ∀ x : E, ∀ t : ℝ, f (x + t • y) = f x + t * v := by
  intro x t
  by_cases ht : 0 ≤ t
  · apply le_antisymm (hpos x t ht)
    have hback := hneg (x + t • y) t ht
    rw [smul_neg, add_neg_cancel_right, mul_neg] at hback
    rw [← sub_eq_add_neg] at hback
    exact le_sub_iff_add_le.mp hback
  · have hs : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht)
    have hle := hneg x (-t) hs
    have hback := hpos (x + t • y) (-t) hs
    rw [neg_smul, add_neg_cancel_right, neg_mul] at hback
    rw [← sub_eq_add_neg] at hback
    exact le_antisymm (by simpa [neg_smul, smul_neg, neg_mul, mul_neg] using hle)
      (le_sub_iff_add_le.mp hback)

end Function
