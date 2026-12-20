/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Secant
public import ReasLib.Analysis.Convex.EffectiveDomain
import ReasLib.Analysis.Convex.Function

/-!
# Secant inequalities on finite-value domains

For an extended-real-valued function, the real part is convex on its
finite-value domain exactly when the domain is convex and each secant
extrapolated along its forward affine ray gives a lower bound at every
point of the ray in the domain. On the real line, the module also gives
the corresponding lower bound to the left of the two secant points.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapters 2 and 3.
-/

public section

/-- If the real part of an extended-real-valued function on the real line is convex on
its finite domain, then the secant through `t₁ < t₂` gives a lower bound on the real
part at `t₁ - Δ` for `Δ ≥ 0`, provided `t₁ - Δ` and `t₂` have finite values. Convexity
of the domain also ensures that `t₁` has a finite value. -/
theorem secant_lower_bound_left_shift_of_finite_values
    {f : ℝ → EReal}
    (hf : ConvexOn ℝ (finite_domain f) (extendedRealRealPart f))
    {t1 t2 Delta : ℝ}
    (hleft : t1 - Delta ∈ finite_domain f)
    (ht2 : t2 ∈ finite_domain f)
    (hDelta : 0 ≤ Delta) (ht : t1 < t2) :
    extendedRealRealPart f (t1 - Delta) ≥
      extendedRealRealPart f t1 +
        (Delta / (t2 - t1)) * (extendedRealRealPart f t1 - extendedRealRealPart f t2) := by
  exact hf.secant_lower_bound_left_shift hleft ht2 hDelta ht

namespace ERealFunction

universe u

/-- The real part of an extended-real-valued function on a real module is convex on
its finite domain if and only if that domain is convex and, for any two points
`x` and `y` in the domain, the secant through them gives a lower bound for the
real part at each forward affine-ray point `y + β • (y - x)` in the domain,
where `β ≥ 0`. -/
theorem convexOn_finiteDomain_iff_affine_ray_inequality
    {X : Type u} [AddCommGroup X] [Module ℝ X] (f : X → EReal) :
    ConvexOn ℝ (finite_domain f) (extendedRealRealPart f) ↔
      Convex ℝ (finite_domain f) ∧
      ∀ ⦃x y : X⦄, x ∈ finite_domain f → y ∈ finite_domain f →
        ∀ ⦃β : ℝ⦄, 0 ≤ β →
          y + β • (y - x) ∈ finite_domain f →
            extendedRealRealPart f (y + β • (y - x)) ≥
              extendedRealRealPart f y +
                β * (extendedRealRealPart f y - extendedRealRealPart f x) := by
  constructor
  · intro hf
    refine ⟨hf.1, ?_⟩
    exact (convexOn_iff_affine_ray_inequality (finite_domain f) (extendedRealRealPart f) hf.1).mp hf
  · rintro ⟨hdom, hray⟩
    exact (convexOn_iff_affine_ray_inequality (finite_domain f) (extendedRealRealPart f) hdom).mpr hray

end ERealFunction
