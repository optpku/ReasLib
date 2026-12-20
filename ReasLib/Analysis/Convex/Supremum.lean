/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Guangxuan Pan, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Continuous
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Pointwise suprema of convex functions

The pointwise supremum of a nonempty family of real-valued convex functions
on a common domain is convex when the values at each point of the domain are
bounded above. If the domain is the whole of a finite-dimensional real normed
space, the supremum is also continuous.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 10.
-/

public section

/-- A nonempty family of convex functions on a common convex domain has a convex pointwise
supremum when its values are bounded above at every point of the domain. -/
theorem ConvexOn.sSup_range {E T : Type*} [AddCommMonoid E] [Module ℝ E] [Nonempty T]
    {S : Set E} (f : E → T → ℝ) (hconv : ∀ t, ConvexOn ℝ S (fun x => f x t))
    (hbdd : ∀ x ∈ S, BddAbove (Set.range (f x))) :
    ConvexOn ℝ S (fun x => sSup (Set.range (f x))) := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  refine ⟨(hconv t₀).1, ?_⟩
  intro x hx y hy a b ha hb hab
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  have hxy : f (a • x + b • y) t ≤ a * f x t + b * f y t := by
    simpa only [smul_eq_mul] using (hconv t).2 hx hy ha hb hab
  simpa only [smul_eq_mul] using hxy.trans
    (add_le_add
      (mul_le_mul_of_nonneg_left (le_csSup (hbdd x hx) (Set.mem_range_self t)) ha)
      (mul_le_mul_of_nonneg_left (le_csSup (hbdd y hy) (Set.mem_range_self t)) hb))

/-- On a finite-dimensional real normed space, the pointwise supremum of a nonempty family
of everywhere convex real-valued functions is convex and continuous if the values are
bounded above at each point. -/
theorem convexOn_continuous_sSup_range {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nonempty T]
    (f : E → T → ℝ) (hconv : ∀ t, ConvexOn ℝ Set.univ (fun x => f x t))
    (hbdd : ∀ x, BddAbove (Set.range (f x))) :
    (let h : E → ℝ := fun x => sSup (Set.range (f x))
    ConvexOn ℝ Set.univ h ∧ Continuous h) := by
  have hh := ConvexOn.sSup_range f hconv (fun x _ => hbdd x)
  exact ⟨hh, continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hh)⟩
