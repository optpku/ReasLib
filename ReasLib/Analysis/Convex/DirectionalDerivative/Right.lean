/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.RightDirectionalDerivative
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Right directional derivatives of real-valued convex functions

A real-valued convex function on a whole real normed space restricts to a
convex function of the line parameter. Its secant quotients from the base
point are nondecreasing in the positive step size. The right directional
derivative exists and is bounded above by every positive secant quotient.
The same bound holds for the two-sided line derivative whenever it exists.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming* (2006), Chapter 14.
-/

public section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Restricting a convex function to the affine ray
`t ↦ x + t • d` preserves convexity on `Set.univ`. -/
private lemma convexOn_along_ray
    (f : X → ℝ)
    (x d : X)
    (h_convex : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ f (x + t • d)) := by
  have hray :
      (fun t : ℝ ↦ f (x + t • d)) =
        f ∘ AffineMap.lineMap (k := ℝ) x (x + d) := by
    funext t
    simp [Function.comp, AffineMap.lineMap_apply_module', sub_eq_add_neg,
      add_assoc, add_comm]
  -- Convexity is stable under precomposition with affine maps.
  simpa [hray] using (h_convex.comp_affineMap (AffineMap.lineMap (k := ℝ) x (x + d)))

/-- For a convex function, the secant quotient along a fixed
ray is monotone in the positive time parameter. -/
lemma convex_secantQuotient_monotone_along_ray
    (f : X → ℝ)
    (x d : X)
    (h_convex : ConvexOn ℝ Set.univ f) :
    MonotoneOn (fun t : ℝ ↦ (f (x + t • d) - f x) / t) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • d)
  have hg_convex : ConvexOn ℝ Set.univ g :=
    convexOn_along_ray f x d h_convex
  intro s hs t ht hst
  have hs' : s ∈ {y : ℝ | y ∈ Set.univ ∧ 0 < y} := by simpa [Set.Ioi] using hs
  have ht' : t ∈ {y : ℝ | y ∈ Set.univ ∧ 0 < y} := by simpa [Set.Ioi] using ht
  -- The scalar convex-derivative API says exactly that the secant slopes from `0` increase.
  have hmono :=
    hg_convex.monotoneOn_slope_gt (x := 0) (by simp : (0 : ℝ) ∈ Set.univ) hs' ht' hst
  simpa [g, slope_def_field] using hmono

/-- Convexity along the ray through `x` in direction `d`
produces the right directional derivative at `x`. -/
lemma convex_hasOneSidedDirectionalDerivAt_along_ray
    (f : X → ℝ)
    (x d : X)
    (h_convex : ConvexOn ℝ Set.univ f) :
    HasOneSidedDirectionalDerivAt f (oneSidedDirectionalDeriv f x d) x d := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • d)
  have hg_convex : ConvexOn ℝ Set.univ g :=
    convexOn_along_ray f x d h_convex
  have hg_Ioi :
      HasDerivWithinAt g (derivWithin g (Set.Ioi 0) 0) (Set.Ioi 0) 0 :=
    hg_convex.hasDerivWithinAt_rightDeriv_of_mem_interior (x := 0) (by simp)
  have hg_Ici :
      HasDerivWithinAt g (derivWithin g (Set.Ici 0) 0) (Set.Ici 0) 0 := by
    -- Move the right derivative from `Ioi` to the closed half-line `Ici`.
    rw [← derivWithin_Ioi_eq_Ici g 0]
    exact hg_Ioi.Ici_of_Ioi
  simpa [HasOneSidedDirectionalDerivAt, oneSidedDirectionalDeriv, g] using hg_Ici

/-- The convex right directional derivative at `x` is bounded
above by every positive secant quotient along the ray `x + t • d`. -/
lemma oneSidedDirectionalDeriv_le_secant_along_ray_of_convexOn
    (f : X → ℝ)
    (x d : X)
    (h_convex : ConvexOn ℝ Set.univ f)
    {t : ℝ}
    (ht : 0 < t) :
    oneSidedDirectionalDeriv f x d ≤ (f (x + t • d) - f x) / t := by
  let g : ℝ → ℝ := fun s ↦ f (x + s • d)
  have hg_convex : ConvexOn ℝ Set.univ g :=
    convexOn_along_ray f x d h_convex
  have hbound :
      derivWithin g (Set.Ioi 0) 0 ≤ slope g 0 t :=
    hg_convex.rightDeriv_le_slope_of_mem_interior (x := 0) (by simp) (by simp) ht
  -- Rewrite the scalar right-derivative estimate back to the ray quotient.
  simpa [oneSidedDirectionalDeriv, g, slope_def_field, derivWithin_Ioi_eq_Ici] using hbound

/-- For a convex function on the whole space, an existing line derivative at `x` in direction
`d` is bounded above by the secant quotient along `x + t • d` for every positive `t`. -/
theorem lineDeriv_le_secant_of_convexOn
    {f : X → ℝ} {x d : X} {t : ℝ}
    (h_convex : ConvexOn ℝ Set.univ f)
    (hline : HasLineDerivAt ℝ f (lineDeriv ℝ f x d) x d)
    (ht : 0 < t) :
    lineDeriv ℝ f x d ≤ (f (x + t • d) - f x) / t := by
  rw [← hline.oneSidedDirectionalDeriv_eq]
  exact oneSidedDirectionalDeriv_le_secant_along_ray_of_convexOn f x d h_convex ht
