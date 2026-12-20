/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import ReasLib.Analysis.Convex.PositiveCone.Convexity
import Mathlib.Tactic.Abel

/-!
# Translation recession cones

The translation recession cone consists of displacements whose left
translations carry a set into itself. It contains zero and is closed under
addition. For a real convex set it is convex and stable under positive
scaling, and natural multiples of its directions generate points in the
original set from each of its points.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 6.
-/

@[expose] public section

open scoped Pointwise

universe u

namespace Set

variable {E : Type u} [Add E]

/-- The translation recession cone of `C` consists of the vectors `x` whose left translates
`{x} + C` are contained in `C`. -/
def translationRecessionCone (C : Set E) : Set E :=
  {x : E | ({x} : Set E) + C ⊆ C}

/-- Membership in the translation recession cone means that translating `C` on the left by
`x` keeps it inside `C`. -/
theorem mem_translationRecessionCone_iff {C : Set E} {x : E} :
    x ∈ translationRecessionCone C ↔ ({x} : Set E) + C ⊆ C := by
  rfl

section

variable {E : Type u} [AddCommGroup E]

/-- The sum of two translation recession directions is a translation recession direction,
since their translations compose. -/
lemma translationRecessionCone_add_mem {C : Set E} {x y : E} (hx : x ∈ translationRecessionCone C) (hy : y ∈ translationRecessionCone C) :
    x + y ∈ translationRecessionCone C := by
  -- Unfold both recession hypotheses into translate-inclusion statements.
  rw [mem_translationRecessionCone_iff] at hx hy ⊢
  intro z hz
  rcases Set.mem_add.1 hz with ⟨w, hw, c, hc, rfl⟩
  have hw' : w = x + y := by
    simpa using hw
  subst w
  -- First translate by `y`, then by `x`.
  have hyc : y + c ∈ C := by
    exact hy (Set.add_mem_add (by simp) hc)
  have hxyc : x + (y + c) ∈ C := by
    exact hx (Set.add_mem_add (by simp) hyc)
  simpa [add_assoc] using hxyc

/-- Zero belongs to the translation recession cone of every set, since translation by zero
fixes every point. -/
theorem zero_mem_recessionCone (C : Set E) :
    (0 : E) ∈ translationRecessionCone C := by
  -- Unfold the defining translate condition and simplify.
  rw [mem_translationRecessionCone_iff]
  intro z hz
  simpa using hz

variable [Module ℝ E]

/-- The translation recession cone of a convex set is convex. Convex combinations of
translations act on each point by taking the same combination of its translates. -/
theorem recessionCone_convex {C : Set E} (hC_convex : Convex ℝ C) :
    Convex ℝ (translationRecessionCone C) := by
  -- Rewrite convexity of `translationRecessionCone C` into closure under affine combinations.
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  rw [mem_translationRecessionCone_iff] at hx hy ⊢
  intro z hz
  rcases Set.mem_add.1 hz with ⟨w, hw, c, hc, rfl⟩
  have hw' : w = a • x + b • y := by
    simpa using hw
  subst w
  -- Apply the recession hypotheses to the common base point `c`.
  have hxz : x + c ∈ C := by
    exact hx (Set.add_mem_add (by simp) hc)
  have hyz : y + c ∈ C := by
    exact hy (Set.add_mem_add (by simp) hc)
  -- Convexity of `C` then keeps the same affine combination inside `C`.
  have hcombo : a • (x + c) + b • (y + c) ∈ C := by
    exact (convex_iff_add_mem.1 hC_convex) hxz hyz ha hb hab
  have hrewrite : a • (x + c) + b • (y + c) = a • x + b • y + c := by
    calc
      a • (x + c) + b • (y + c) = (a • x + a • c) + (b • y + b • c) := by
        rw [smul_add, smul_add]
      _ = (a • x + b • y) + (a • c + b • c) := by
        abel
      _ = (a • x + b • y) + (a + b) • c := by
        rw [← add_smul]
      _ = (a • x + b • y) + c := by
        rw [hab, one_smul]
  exact hrewrite ▸ hcombo

/-- The translation recession set of a real convex set is a strictly positive cone.
Convexity and zero membership combine with additive closure to give positive scaling. -/
theorem recessionCone_isCone {C : Set E} (hC_convex : Convex ℝ C) :
    IsPositiveCone (translationRecessionCone C) := by
  have h0 := zero_mem_recessionCone C
  have hAdd : translationRecessionCone C + translationRecessionCone C ⊆ translationRecessionCone C := by
    intro z hz
    rcases Set.mem_add.1 hz with ⟨x, hx, y, hy, rfl⟩
    exact translationRecessionCone_add_mem hx hy
  exact (Convex.isCone_iff_add_subset (recessionCone_convex hC_convex) h0).2 hAdd


/-- If `x` is a recession direction of a convex set `C` and `y ∈ C`, then
`(n : ℝ) • x + y` belongs to `C` for every natural number `n`. -/
lemma nat_ray_point_mem_of_mem_recessionCone {C : Set E} {x y : E} (hC_convex : Convex ℝ C)
    (hx : x ∈ translationRecessionCone C) (hy : y ∈ C) (n : ℕ) :
    ((n : ℝ) • x + y) ∈ C := by
  have hnx : (n : ℝ) • x ∈ translationRecessionCone C := by
    cases n with
    | zero =>
        simpa using zero_mem_recessionCone C
    | succ k =>
        exact (recessionCone_isCone hC_convex).smul_subset
          (Nat.cast_pos.mpr (Nat.succ_pos k)) (Set.smul_mem_smul_set hx)
  exact (mem_translationRecessionCone_iff.mp hnx) (Set.add_mem_add (by simp) hy)

end

end Set
