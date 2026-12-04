/-
Copyright (c) 2024 Wanyi He, Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanyi He, Chenyi Li
-/
/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Convex.Subdifferential.Within.Defs

/-!
# Basic properties of subdifferentials within a set

The continuous-dual subdifferential within a set consists of the affine
minorants based at a fixed point. It is closed and convex, enlarges when
the test set shrinks, and is invariant under changes to the function away
from the test set and base point.

Zero is a subgradient exactly when the base point minimizes the function
over the test set. The module also gives monotonicity for base points in
the set and the rule for positive rescaling of the function.
-/

@[expose] public section

open Set

/-- Restricting the support domain enlarges the continuous-dual support set. -/
theorem subdifferentialWithinAt_antitone {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s t : Set E} {x : E} (h : t⊆s) :
    subdifferentialWithinAt f s x ⊆ subdifferentialWithinAt f t x := by
  intro g hg y hy
  exact hg y (h hy)

/-- Zero is a support precisely at a minimum, with no convexity, continuity or domain-membership assumption. -/
theorem zero_mem_subdifferentialWithinAt_iff {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} {x : E} :
    (0 : StrongDual ℝ E)∈subdifferentialWithinAt f s x ↔ IsMinOn f s x := by
  rw [mem_subdifferentialWithinAt]
  simp only [ContinuousLinearMap.zero_apply,add_zero]
  rfl


open Set

/-- Support depends only on the function on its domain and at its base point. -/
theorem subdifferentialWithinAt_congr {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {s : Set E} {x : E} (hx : f x = g x) (hfg : EqOn f g s) :
    subdifferentialWithinAt f s x = subdifferentialWithinAt g s x := by
  ext p
  constructor <;> intro hp y hy
  · rw [← hx, ← hfg hy]; exact hp y hy
  · rw [hx, hfg hy]; exact hp y hy

/-- The support set is an intersection of closed affine halfspaces. -/
theorem isClosed_subdifferentialWithinAt {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (s : Set E) (x : E) : IsClosed (subdifferentialWithinAt f s x) := by
  change IsClosed {p : StrongDual ℝ E | ∀ y ∈ s, f x + p (y-x) ≤ f y}
  simp only [setOf_forall]
  exact isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_le (continuous_const.add (continuous_eval_const (y-x))) continuous_const

/-- Convexity of support sets requires no convexity of the function. -/
theorem convex_subdifferentialWithinAt {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (s : Set E) (x : E) : Convex ℝ (subdifferentialWithinAt f s x) := by
  intro p hp q hq a b ha hb hab y hy
  have hp' := mul_le_mul_of_nonneg_left (hp y hy) ha
  have hq' := mul_le_mul_of_nonneg_left (hq y hy) hb
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hfx : a * f x + b * f x = f x := by rw [← add_mul, hab, one_mul]
  have hfy : a * f y + b * f y = f y := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- Two supporting functionals give a monotone pairing on their shared support domain. -/
theorem subdifferentialWithinAt_monotone {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} {p q : StrongDual ℝ E} {x y : E}
    (hp : p ∈ subdifferentialWithinAt f s x) (hq : q ∈ subdifferentialWithinAt f s y)
    (hx : x ∈ s) (hy : y ∈ s) : 0 ≤ (p-q) (x-y) := by
  have hp' := hp y hy
  have hq' := hq x hx
  rw [← neg_sub x y, map_neg] at hp'
  simp only [ContinuousLinearMap.sub_apply]
  linarith


open Set
open scoped Pointwise

/-- Positive scaling commutes with the support set on any domain. -/
theorem subdifferentialWithinAt_pos_smul {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} {x : E} {c : ℝ} (hc : 0 < c) :
    subdifferentialWithinAt (c • f) s x = c • subdifferentialWithinAt f s x := by
  ext p
  constructor
  · intro hp
    refine ⟨c⁻¹ • p, ?_, smul_inv_smul₀ hc.ne' p⟩
    intro y hy
    have h := mul_le_mul_of_nonneg_left (hp y hy) (inv_nonneg.mpr hc.le)
    simpa only [Pi.smul_apply,smul_eq_mul,ContinuousLinearMap.smul_apply,mul_add,
      ← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] using h
  · rintro ⟨q,hq,rfl⟩ y hy
    have h := mul_le_mul_of_nonneg_left (hq y hy) hc.le
    simpa only [Pi.smul_apply,smul_eq_mul,ContinuousLinearMap.smul_apply,mul_add] using h
