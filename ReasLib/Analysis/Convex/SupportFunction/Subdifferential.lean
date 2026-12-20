/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal
public import ReasLib.Analysis.Convex.Subdifferential.WithTopHomogeneity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subgradients of real-valued support functions

The real-valued support function of a nonempty bounded set is positively
homogeneous. A subgradient at any point is also a subgradient at zero, and its
pairing with the point equals the support value there. For a centrally symmetric
set, evenness then gives a nonnegative lower bound for the sum of two support
values plus the subgradient pairing with their displacement.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, Chapter 7.
-/

public section

open scoped WithTopConvexAnalysis

universe u

namespace SupportFunction

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real-valued primal support function of a nonempty bounded set is positively
homogeneous of degree one on the whole space. -/
lemma support_function_toReal_posHomogeneous
    (S : Set E) (hS_nonempty : S.Nonempty) (_hS_bounded : Bornology.IsBounded S) :
    IsPositivelyHomogeneousOn 1 Set.univ (fun x ↦ (support_function_primal S x).toReal) where
  smul_mem := by
    intro x hx τ
    exact Set.mem_univ _
  map_smul := by
    intro x hx τ
    simpa only [Real.rpow_eq_pow, Real.rpow_one, smul_eq_mul, EReal.toReal_mul,
      EReal.coe_nnreal_eq_coe_real, EReal.toReal_coe] using
      congrArg EReal.toReal (support_function_primal_nnreal_smul S hS_nonempty x τ)

/-- For the pointwise `WithTop ℝ` lift of a real-valued function, unconstrained subgradient
membership is equivalent to constrained subgradient membership on the whole space. -/
private lemma mem_lifted_subdiff_iff_univ
    {h : E → ℝ} {x g : E} :
    g ∈ ∂ (fun z ↦ (h z : WithTop ℝ))(x) ↔
      g ∈ ∂[Set.univ] (fun z ↦ (h z : WithTop ℝ))(x) := by
  rw [mem_subdifferential_coe_real_iff, mem_constrainedSubdifferential_iff]
  constructor
  · intro hg
    refine ⟨Set.mem_univ x, by simp [withTopEffectiveDomain], ?_⟩
    intro y _
    exact_mod_cast hg y
  · rintro ⟨_, _, hg⟩ y
    exact_mod_cast hg (Set.mem_univ y)

/-- The real-valued primal support function of a centrally symmetric set is even. -/
lemma support_function_toReal_even
    (S : Set E) (hS_centrallySymmetric : ∀ ⦃s : E⦄, s ∈ S → -s ∈ S) (z : E) :
    (support_function_primal S (-z)).toReal = (support_function_primal S z).toReal := by
  have hξ : support_function_primal S (-z) = support_function_primal S z := by
    rw [support_function_primal_apply_eq_sSup, support_function_primal_apply_eq_sSup]
    refine le_antisymm ?_ ?_
    · refine sSup_le ?_
      rintro _ ⟨s, hs, rfl⟩
      have hneg : -s ∈ S := hS_centrallySymmetric hs
      calc
        ((inner ℝ s (-z) : ℝ) : EReal) = ((inner ℝ (-s) z : ℝ) : EReal) := by
          simp [inner_neg_left, inner_neg_right]
        _ ≤ sSup ((fun g ↦ ↑(inner ℝ g z)) '' S) := le_sSup ⟨-s, hneg, rfl⟩
    · refine sSup_le ?_
      rintro _ ⟨s, hs, rfl⟩
      have hneg : -s ∈ S := hS_centrallySymmetric hs
      calc
        ((inner ℝ s z : ℝ) : EReal) = ((inner ℝ (-s) (-z) : ℝ) : EReal) := by
          simp [inner_neg_left, inner_neg_right]
        _ ≤ sSup ((fun g ↦ ↑(inner ℝ g (-z))) '' S) := le_sSup ⟨-s, hneg, rfl⟩
  exact congrArg EReal.toReal hξ

/-- For a nonempty bounded set, every whole-space subgradient of the real-valued primal
support function at `x` is also a subgradient at zero, and its pairing with `x` equals the
support value at `x`. -/
lemma support_function_toReal_subgrad_touch
    (S : Set E) (hS_nonempty : S.Nonempty) (hS_bounded : Bornology.IsBounded S)
    {x g : E}
    (hg : g ∈ ∂[Set.univ] (fun z ↦ ((support_function_primal S z).toReal : WithTop ℝ))(x)) :
    g ∈ ∂ (fun z ↦ ((support_function_primal S z).toReal : WithTop ℝ))(0) ∧
      inner ℝ g x = (support_function_primal S x).toReal := by
  have hf_hom :
      IsPositivelyHomogeneousOn 1 Set.univ (fun z ↦ (support_function_primal S z).toReal) :=
    support_function_toReal_posHomogeneous S hS_nonempty hS_bounded
  have hg_top : g ∈ ∂ (fun z ↦ ((support_function_primal S z).toReal : WithTop ℝ))(x) :=
    mem_lifted_subdiff_iff_univ.mpr hg
  rw [subdifferential_eq_subdifferential_zero_of_posHomogeneous hf_hom x] at hg_top
  exact hg_top

/-- If `f` is the real-valued primal support function of a nonempty bounded centrally
symmetric set, every whole-space subgradient `g` at `x` satisfies
`0 ≤ f y + f x + inner ℝ g (y - x)` for every `y`. -/
theorem support_function_toReal_pairwise_nonneg
    (S : Set E) (hS_nonempty : S.Nonempty) (hS_bounded : Bornology.IsBounded S)
    (hS_centrallySymmetric : ∀ ⦃s : E⦄, s ∈ S → -s ∈ S) :
    ∀ ⦃x y g : E⦄, x ∈ Set.univ → y ∈ Set.univ →
      g ∈ ∂[Set.univ] (fun z ↦ ((support_function_primal S z).toReal : WithTop ℝ))(x) →
      0 ≤ (support_function_primal S y).toReal + (support_function_primal S x).toReal +
        inner ℝ g (y - x) := by
  have hf_hom :
      IsPositivelyHomogeneousOn 1 Set.univ (fun z ↦ (support_function_primal S z).toReal) :=
    support_function_toReal_posHomogeneous S hS_nonempty hS_bounded
  have hzero : (support_function_primal S (0 : E)).toReal = 0 := by
    simpa [Real.rpow_one] using hf_hom.map_smul (Set.mem_univ (0 : E)) (0 : NNReal)
  intro x y g _hx _hy hg
  rcases support_function_toReal_subgrad_touch S hS_nonempty hS_bounded hg with ⟨hg_zero, htouch⟩
  have hminus :
      (support_function_primal S (-y)).toReal ≥
        (support_function_primal S (0 : E)).toReal + inner ℝ g (-y - 0) :=
    mem_subdifferential_coe_real_iff.mp hg_zero (-y)
  have hnonneg : 0 ≤ (support_function_primal S y).toReal + inner ℝ g y := by
    -- Evenness turns the origin subgradient inequality at `-y` into a lower bound at `y`.
    have hyineq : (support_function_primal S y).toReal ≥ -inner ℝ g y := by
      rw [support_function_toReal_even S hS_centrallySymmetric y, hzero] at hminus
      simpa [sub_eq_add_neg, inner_neg_right] using hminus
    linarith
  -- The touching identity cancels the terms involving `x`.
  have hrewrite :
      (support_function_primal S y).toReal + (support_function_primal S x).toReal +
          inner ℝ g (y - x) =
        (support_function_primal S y).toReal + inner ℝ g y := by
    rw [inner_sub_right, htouch]
    ring
  rw [hrewrite]
  exact hnonneg

end SupportFunction

end
