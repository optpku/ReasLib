/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous affine maps on normed spaces

The norm of the linear part bounds the displacement of a continuous affine map
by a constant times the displacement of its input. For real-valued maps, a
continuous affine minorant of a linear functional must have that functional as
its linear part. Consequently a discontinuous linear functional admits no
continuous affine minorant on the whole space.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 10.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 9.
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

namespace ContinuousAffineMap

/-- The displacement of a continuous affine map is bounded by the operator norm of its
linear part times the displacement of its argument. -/
theorem norm_sub_le (φ : E →ᴬ[𝕜] V) (x y : E) :
    ‖φ x - φ y‖ ≤ ‖φ.contLinear‖ * ‖x - y‖ := by
  have hmap : φ.contLinear (x - y) = φ x - φ y := by
    simpa [vsub_eq_sub] using φ.contLinear_apply_vsub x y
  calc
    ‖φ x - φ y‖ = ‖φ.contLinear (x - y)‖ := by rw [hmap]
    _ ≤ ‖φ.contLinear‖ * ‖x - y‖ := φ.contLinear.le_opNorm (x - y)

end ContinuousAffineMap

end

section Real

universe u

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace ContinuousAffineMap

/-- An affine minorant of a real linear functional gives upper and lower bounds on the
difference between the functional and the affine map's continuous linear part. -/
private lemma linear_gap_bounds_of_le_linear
    (f : H →ₗ[ℝ] ℝ) (g : H →ᴬ[ℝ] ℝ) (hminor : ∀ x : H, g x ≤ f x) (y : H) :
    g 0 ≤ f y - g.contLinear y ∧ f y - g.contLinear y ≤ - g 0 := by
  constructor
  · -- Rewrite the affine map at `y` as its linear part plus its constant term.
    have hy := hminor y
    rw [g.decomp, Pi.add_apply, Function.const_apply] at hy
    linarith
  · -- Apply the same bound at `-y` and use oddness of the linear terms.
    have hneg := hminor (-y)
    rw [g.decomp, Pi.add_apply, Function.const_apply, ContinuousLinearMap.map_neg] at hneg
    have hfneg : f (-y) = - f y := by
      rw [f.map_neg]
    rw [hfneg] at hneg
    linarith

/-- For an affine minorant of a real linear functional, the absolute difference between
their linear parts, multiplied by any positive scalar, is bounded above by `-g 0`. -/
private lemma mul_abs_linear_gap_le_of_le_linear
    (f : H →ₗ[ℝ] ℝ) (g : H →ᴬ[ℝ] ℝ) (hminor : ∀ x : H, g x ≤ f x) (x : H) {t : ℝ}
    (ht : 0 < t) :
    t * |f x - g.contLinear x| ≤ - g 0 := by
  have hbounds := linear_gap_bounds_of_le_linear f g hminor (t • x)
  have habs : |f (t • x) - g.contLinear (t • x)| ≤ - g 0 := by
    -- Convert the two-sided defect bound into an absolute-value estimate.
    rw [abs_le]
    simpa using hbounds
  have hrewrite : t * (f x - g.contLinear x) = f (t • x) - g.contLinear (t • x) := by
    -- Linearity moves the scaling factor from the vector input to the scalar output.
    calc
      t * (f x - g.contLinear x) = t * f x - t * g.contLinear x := by ring
      _ = f (t • x) - g.contLinear (t • x) := by
        simp [smul_eq_mul]
  calc
    t * |f x - g.contLinear x| = |t * (f x - g.contLinear x)| := by
      rw [abs_mul, abs_of_pos ht]
    _ = |f (t • x) - g.contLinear (t • x)| := by rw [hrewrite]
    _ ≤ - g 0 := habs

/-- If a continuous affine map `g` is pointwise below a real linear functional `f`,
then `f` agrees pointwise with the continuous linear part of `g`. -/
public theorem eq_contLinear_apply_of_le_linear
    (f : H →ₗ[ℝ] ℝ) (g : H →ᴬ[ℝ] ℝ) (hminor : ∀ x : H, g x ≤ f x) (x : H) :
    f x = g.contLinear x := by
  have hg0_le : g 0 ≤ 0 := by
    -- Evaluating the defect bound at `0` shows that the affine constant term is nonpositive.
    simpa using (linear_gap_bounds_of_le_linear f g hminor (0 : H)).1
  have hneg0 : 0 ≤ - g 0 := by
    linarith
  by_contra hneq
  have hd : f x - g.contLinear x ≠ 0 := sub_ne_zero.mpr hneq
  have habs : 0 < |f x - g.contLinear x| := abs_pos.mpr hd
  let t : ℝ := (- g 0 + 1) / |f x - g.contLinear x|
  have hnum : 0 < - g 0 + 1 := by
    -- Adding `1` gives a strictly positive numerator for the scaling factor.
    linarith
  have ht : 0 < t := by
    -- The chosen scaling factor is positive because both numerator and denominator are positive.
    dsimp [t]
    exact div_pos hnum habs
  have hscaled := mul_abs_linear_gap_le_of_le_linear f g hminor x ht
  have ht_eval : t * |f x - g.contLinear x| = - g 0 + 1 := by
    -- Evaluate the scaled absolute value explicitly to contradict the uniform upper bound.
    dsimp [t]
    have hden : |f x - g.contLinear x| ≠ 0 := ne_of_gt habs
    calc
      ((-g 0 + 1) / |f x - g.contLinear x|) * |f x - g.contLinear x|
          = ((-g 0 + 1) * (|f x - g.contLinear x|)⁻¹) * |f x - g.contLinear x| := by
              rw [div_eq_mul_inv]
      _ = (-g 0 + 1) * ((|f x - g.contLinear x|)⁻¹ * |f x - g.contLinear x|) := by ring
      _ = -g 0 + 1 := by rw [inv_mul_cancel₀ hden, mul_one]
  nlinarith

end ContinuousAffineMap

namespace LinearMap

/-- A discontinuous real linear functional on a normed space has no pointwise
continuous affine minorant. -/
public theorem not_exists_continuousAffineMap_le
    (f : H →ₗ[ℝ] ℝ) (hf : ¬ Continuous f) :
    ¬ ∃ g : H →ᴬ[ℝ] ℝ, ∀ x : H, g x ≤ f x := by
  rintro ⟨g, hminor⟩
  have hEq : ∀ x : H, f x = g.contLinear x := by
    -- The scaling argument forces the defect `f - g.contLinear` to vanish at every point.
    intro x
    exact ContinuousAffineMap.eq_contLinear_apply_of_le_linear f g hminor x
  have hfun : (f : H → ℝ) = (g.contLinear : H → ℝ) := by
    -- Extensionality turns the pointwise identity into equality of maps.
    funext x
    exact hEq x
  apply hf
  -- The linear part of a continuous affine map is continuous, so `f` is continuous as well.
  rw [hfun]
  exact g.contLinear.continuous

end LinearMap

end Real
