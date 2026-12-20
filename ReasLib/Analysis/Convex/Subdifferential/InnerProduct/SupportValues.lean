/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
public import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProductExistence

/-!
# Affine support values of a convex function

`subgradientSupportValues f x y` collects the values at `x` of affine supports obtained
from vector subgradients at `y`. For a globally convex real-valued function on a
finite-dimensional inner-product space, each such value is at most `f x`. The supports
based at `x` attain `f x`, so taking the supremum over base points and subgradients
recovers the function.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 14.
-/

@[expose] public section

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The values `f y + inner ℝ g (x - y)` of the affine supports at `y`, evaluated at `x`,
as `g` ranges over the vector subgradients of `f` at `y`. -/
def subgradientSupportValues (f : E → ℝ) (x y : E) : Set ℝ :=
  {r | ∃ g ∈ innerProductSubdifferentialAt f y, f y + inner ℝ g (x - y) = r}

/-- A value belongs to the support family based at `y` exactly when a vector subgradient at
`y` realizes it as the affine value `f y + inner ℝ g (x - y)` at `x`. -/
theorem mem_subgradientSupportValues_iff (f : E → ℝ) (x y : E) (r : ℝ) :
    r ∈ subgradientSupportValues f x y ↔
      ∃ g ∈ innerProductSubdifferentialAt f y, f y + inner ℝ g (x - y) = r :=
  Iff.rfl

variable [FiniteDimensional ℝ E]

/-- For a real-valued convex function on a whole finite-dimensional real inner product space,
the supremum of affine support values based at `y` and evaluated at `x` is at most `f x`. -/
theorem sSup_subgradientSupportValues_le (f : E → ℝ) (hf : ConvexOn ℝ Set.univ f) (x y : E) :
    sSup (subgradientSupportValues f x y) ≤ f x := by
  obtain ⟨g, hg⟩ := hf.innerProductSubdifferentialAt_nonempty y
  refine csSup_le ⟨_, (mem_subgradientSupportValues_iff f x y _).2 ⟨g, hg, rfl⟩⟩ ?_
  intro r hr
  obtain ⟨v, hv, rfl⟩ := (mem_subgradientSupportValues_iff f x y r).1 hr
  exact (mem_innerProductSubdifferentialAt_iff_affine_support.1 hv) x

/-- For a real-valued convex function on a whole finite-dimensional real inner product space,
the affine support family based at `x` contains the touching value `f x`, giving a lower bound
on its supremum at `x`. -/
theorem le_sSup_subgradientSupportValues_self (f : E → ℝ)
    (hf : ConvexOn ℝ Set.univ f) (x : E) : f x ≤ sSup (subgradientSupportValues f x x) := by
  obtain ⟨g, hg⟩ := hf.innerProductSubdifferentialAt_nonempty x
  have hmem : f x ∈ subgradientSupportValues f x x :=
    (mem_subgradientSupportValues_iff f x x _).2 ⟨g, hg, by simp⟩
  have hbdd : BddAbove (subgradientSupportValues f x x) := by
    refine ⟨f x, ?_⟩
    intro r hr
    obtain ⟨v, _, rfl⟩ := (mem_subgradientSupportValues_iff f x x r).1 hr
    simp
  exact le_csSup hbdd hmem

/-- A real-valued convex function on a whole finite-dimensional real inner product space
equals at each `x` the double supremum of the affine support values at `x`, over all base
points `y` and all vector subgradients at `y`. -/
theorem ConvexOn.eq_sSup_subgradientSupportValues {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x : E) :
    f x = sSup (Set.range fun y : E ↦ sSup (subgradientSupportValues f x y)) := by
  let values := Set.range fun y : E ↦ sSup (subgradientSupportValues f x y)
  have hupper : ∀ r ∈ values, r ≤ f x := by
    rintro r ⟨y, rfl⟩
    exact sSup_subgradientSupportValues_le f hf x y
  have hmem : sSup (subgradientSupportValues f x x) ∈ values := Set.mem_range_self x
  exact le_antisymm
    ((le_sSup_subgradientSupportValues_self f hf x).trans (le_csSup ⟨f x, hupper⟩ hmem))
    (csSup_le ⟨_, hmem⟩ hupper)
