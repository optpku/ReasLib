/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.InvariantLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recognizing an invariant line and projecting an optimum
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped RealInnerProductSpace Gradient

variable {u x y d o : E}

variable [CompleteSpace E] {f : E → ℝ} {w : E}

namespace Axis

/-- Reflection across the given line is one way to recognize a
preserved line from the objective alone. -/
theorem of_reflection (hf : Differentiable ℝ f) (hu : ‖u‖ = 1)
    (hs : ∀ x, Along u (x-o) → ∀ d, ⟪u,d⟫ = 0 → f (x+d) = f (x-d)) :
    Axis f o u := by
  refine ⟨hu,?_⟩
  intro x hx d hd
  have ha (v : E) : HasDerivAt (fun t : ℝ => f (x+t • v)) ⟪∇ f x,v⟫ 0 := by
    have h : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
      simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
    have h'' : HasGradientAt f (∇ f x) (x+(0:ℝ) • v) := by simpa using (hf x).hasGradientAt
    exact h''.hasFDerivAt.comp_hasDerivAt _ h
  have he : (fun t : ℝ => f (x+t • d)) = fun t : ℝ => f (x+t • (-d)) := by
    funext t
    rw [smul_neg,← sub_eq_add_neg]
    exact hs x hx _ (by rw [real_inner_smul_right,hd,mul_zero])
  have hp := ha d
  rw [he] at hp
  have hq := hp.unique (ha (-d))
  rw [inner_neg_right] at hq
  linarith

/-- A convex radial profile need not be supplied explicitly. Equality
of values on spheres suffices. -/
theorem of_radial (hf : Differentiable ℝ f) (hu : ‖u‖ = 1)
    (hw : Along u (w-o))
    (hr : ∀ x y : E, ‖x-w‖ = ‖y-w‖ → f x = f y) : Axis f o u := by
  refine of_reflection hf hu fun x hx d hd => hr _ _ ?_
  rw [add_sub_right_comm,sub_right_comm]
  have h : Along u (x-w) := by simpa only [sub_sub_sub_cancel_right] using hx.sub hw
  apply le_antisymm
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_add_sq_real,norm_sub_sq_real (x-w) d,h d hd]
    linarith
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real,norm_sub_sq_real (x-w) d,h d hd]
  linarith

theorem radial [Nontrivial E] (hf : Differentiable ℝ f) (o : E)
    (hr : ∀ x y : E, ‖x-w‖ = ‖y-w‖ → f x = f y) : ∃ u, Axis f o u := by
  obtain ⟨v,hv,h⟩ : ∃ v : E, v ≠ 0 ∧ (w-o = 0 ∨ w-o = v) := by
    by_cases hw : w-o = 0
    · obtain ⟨v,hv⟩ := exists_ne (0:E)
      exact ⟨v,hv,Or.inl hw⟩
    exact ⟨w-o,hw,Or.inr rfl⟩
  have hp := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  refine ⟨u, of_radial hf hu ?_ hr⟩
  rcases h with h|h
  · rw [h]; exact Along.zero u
  rw [h]
  simpa only [u,smul_inv_smul₀ hp.ne'] using (Along.self u).scale ‖v‖

variable (h : Axis f o u)

include h

/-- Projecting a global solution onto an invariant line gives another
solution at no greater distance from the initial point. -/
theorem solution (hf : Differentiable ℝ f) (hc : ConvexOn ℝ Set.univ f)
    (hw : IsMinOn f Set.univ w) :
    ∃ z v, IsMinOn f Set.univ z ∧ f z = f w ∧ ‖o-z‖ ≤ ‖o-w‖ ∧ ‖v‖ = 1 ∧
      z-o = ‖z-o‖ • v ∧ ∀ a : E, Along u a → Along v a := by
  let a := ⟪u,w-o⟫
  let z := o + a • u
  have hz : z-o = a • u := add_sub_cancel_left _ _
  have ha : Along u (z-o) := by rw [hz]; exact (Along.self _).scale _
  have hb : ⟪u,w-z⟫ = 0 := by
    rw [← sub_sub_sub_cancel_right w z o,hz]
    exact Along.proj_perp h.unit _
  have he : f z = f w := by
    have hh : f z + ⟪∇ f z,w-z⟫ ≤ f w := by
      simpa [gradientWithin, gradient, fderivWithin_univ] using
        hc.lower_tangent_plane z (Set.mem_univ _) (hf z).differentiableWithinAt w (Set.mem_univ _)
    rw [h.grad _ ha _ hb,add_zero] at hh
    exact le_antisymm hh (hw (Set.mem_univ _))
  have hs : ‖z-o‖ = |a| := by rw [hz,norm_smul,h.unit,Real.norm_eq_abs,mul_one]
  have hi : ‖o-z‖ ≤ ‖o-w‖ := by
    rw [norm_sub_rev o z,hs,norm_sub_rev o w]
    simpa only [h.unit,one_mul] using abs_real_inner_le_norm u (w-o)
  have hm : IsMinOn f Set.univ z := fun y hy => he.le.trans (hw hy)
  rcases le_total 0 a with h₁|h₁
  · refine ⟨z,u,hm,he,hi,h.unit,?_,fun _ hx => hx⟩
    rw [hs,abs_of_nonneg h₁,hz]
  refine ⟨z,-u,hm,he,hi,by rw [norm_neg,h.unit],?_,fun _ hx => hx.neg⟩
  rw [hs,abs_of_nonpos h₁,hz,neg_smul,smul_neg,neg_neg]

end Axis

end AcceleratedCubic.Line
