/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Circle.ClosedUnitDisk
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A disk retraction from a fixed-point-free map

A continuous fixed-point-free self-map `f` of the closed complex unit disk would
give a retraction onto the unit circle. The construction sends `x` to the point
where the ray from `f x` through `x` reaches the circle. The larger root of the
quadratic norm equation gives a continuous formula and returns `x` when `x`
is already on the boundary.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 1, Section 6.
-/

public section

noncomputable section

open Complex Metric
open scoped ContinuousMap

namespace Circle

private def rayIntersectionParameter (y x : closedBall (0 : ℂ) 1) : ℝ :=
  let d : ℂ := (x : ℂ) - y
  let a : ℝ := ‖d‖ ^ 2
  let b : ℝ := Complex.re (star (y : ℂ) * d)
  (-b + Real.sqrt (b ^ 2 + a * (1 - ‖(y : ℂ)‖ ^ 2))) / a

/-- The squared norm of the affine line through `y` and `x` is a
quadratic polynomial in the line parameter. -/
private lemma lineMap_norm_sq_eq_quadratic (y x : closedBall (0 : ℂ) 1) (t : ℝ) :
    ‖AffineMap.lineMap (y : ℂ) x t‖ ^ 2 =
      ‖(y : ℂ)‖ ^ 2 + 2 * t * Complex.re (star (y : ℂ) * ((x : ℂ) - y)) +
        t ^ 2 * ‖((x : ℂ) - y)‖ ^ 2 := by
  set d : ℂ := (x : ℂ) - y
  -- Expand the affine combination and collect the real coefficients.
  rw [AffineMap.lineMap_apply_module', Complex.real_smul, add_comm ((t : ℂ) * d) (y : ℂ),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul,
    Complex.normSq_ofReal]
  simp only [Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.im_ofReal_mul]
  ring

/-- Substituting the quadratic-formula parameter into the ray norm
identity produces the equation of the unit circle. -/
private lemma quadratic_formula_solves_unit_norm
    (s a b Δ : ℝ) (ha : a ≠ 0) (hΔ : 0 ≤ Δ) (hΔ_def : Δ = b ^ 2 + a * (1 - s)) :
    s + 2 * ((-b + Real.sqrt Δ) / a) * b + ((-b + Real.sqrt Δ) / a) ^ 2 * a = 1 := by
  -- Expand the quadratic-formula expression and use `sqrt^2 = Δ`.
  have hroot : Real.sqrt Δ ^ 2 = b ^ 2 + a * (1 - s) :=
    (Real.sq_sqrt hΔ).trans hΔ_def
  have hnum : (-b + Real.sqrt Δ) ^ 2 + 2 * (-b + Real.sqrt Δ) * b = a * (1 - s) := by
    nlinarith only [hroot]
  calc
    s + 2 * ((-b + Real.sqrt Δ) / a) * b + ((-b + Real.sqrt Δ) / a) ^ 2 * a =
        s + ((-b + Real.sqrt Δ) ^ 2 + 2 * (-b + Real.sqrt Δ) * b) / a := by
      field_simp [ha]
      ring
    _ = 1 := by
      rw [hnum, mul_div_cancel_left₀ _ ha]
      ring

/-- If a quadratic with positive leading coefficient satisfies the unit norm equation at
parameter `1` and its constant term is at most one, the larger root is `1`. -/
private lemma quadratic_formula_eq_one_of_boundary
    (s a b : ℝ) (ha : a ≠ 0) (ha_nonneg : 0 ≤ a) (hs : 0 ≤ 1 - s)
    (hboundary : s + 2 * b + a = 1) :
    (-b + Real.sqrt (b ^ 2 + a * (1 - s))) / a = 1 := by
  -- On the boundary, the discriminant becomes a square and the positive root is the endpoint.
  have hsum : 0 ≤ a + b := by
    nlinarith [ha_nonneg, hs, hboundary]
  have hdisc : b ^ 2 + a * (1 - s) = (a + b) ^ 2 := by
    rw [show 1 - s = 2 * b + a by linarith only [hboundary]]
    ring
  rw [hdisc, Real.sqrt_sq_eq_abs, abs_of_nonneg hsum, div_eq_iff ha, one_mul]
  ring

/-- The explicit quadratic formula computes the boundary point of the ray from `y` through `x`
whenever `y` and `x` are distinct points of the closed unit disk. -/
-- Proof sketch: expand the norm square of `y + t • (x - y)`, where
-- `t = rayIntersectionParameter y x`, and verify from the quadratic formula that this value is
-- `1`. The closed-ball assumptions ensure the discriminant is nonnegative, while `y ≠ x` keeps
-- the denominator nonzero.
private theorem rayIntersectionPoint_norm_eq_one (y x : closedBall (0 : ℂ) 1) (hxy : y ≠ x) :
    ‖AffineMap.lineMap (y : ℂ) x (rayIntersectionParameter y x)‖ = 1 := by
  let d : ℂ := (x : ℂ) - y
  let a : ℝ := ‖d‖ ^ 2
  let b : ℝ := Complex.re (star (y : ℂ) * d)
  let Δ : ℝ := b ^ 2 + a * (1 - ‖(y : ℂ)‖ ^ 2)
  have hd_ne : d ≠ 0 := by
    -- Fixed-point freeness of the ray direction keeps the quadratic denominator nonzero.
    intro hd
    apply hxy
    apply Subtype.ext
    have hd' : ((x : ℂ) - y) = 0 := by
      simpa [d] using hd
    exact (sub_eq_zero.mp hd').symm
  have ha_pos : 0 < a := by
    exact pow_pos (norm_pos_iff.mpr hd_ne) 2
  have hx_sq_le : ‖(x : ℂ)‖ ^ 2 ≤ 1 := by
    have hx_le : ‖(x : ℂ)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using x.2
    nlinarith [norm_nonneg (x : ℂ)]
  have hx_quad : ‖(x : ℂ)‖ ^ 2 = ‖(y : ℂ)‖ ^ 2 + 2 * b + a := by
    -- Evaluate the quadratic identity at `t = 1`, where the line map lands at `x`.
    simpa [a, b, d] using lineMap_norm_sq_eq_quadratic y x 1
  have haux : a + 2 * b + ‖(y : ℂ)‖ ^ 2 ≤ 1 := by
    nlinarith [hx_sq_le, hx_quad]
  have hΔ_nonneg : 0 ≤ Δ := by
    -- The closed-disk hypothesis ensures the discriminant is nonnegative.
    have hprod : 0 ≤ a * (1 - ‖(y : ℂ)‖ ^ 2 - 2 * b - a) :=
      mul_nonneg ha_pos.le (by linarith only [haux])
    have hsquare : (a + b) ^ 2 ≤ Δ := by
      dsimp only [Δ]
      nlinarith only [hprod]
    exact (sq_nonneg _).trans hsquare
  have hsq : ‖AffineMap.lineMap (y : ℂ) x (rayIntersectionParameter y x)‖ ^ 2 = 1 := by
    -- Substitute the explicit ray parameter into the quadratic norm formula.
    rw [lineMap_norm_sq_eq_quadratic]
    simpa [rayIntersectionParameter, a, b, d, Δ] using
      quadratic_formula_solves_unit_norm (‖(y : ℂ)‖ ^ 2) a b Δ ha_pos.ne' hΔ_nonneg rfl
  have hnorm_nonneg :
      0 ≤ ‖AffineMap.lineMap (y : ℂ) x (rayIntersectionParameter y x)‖ := by
    exact norm_nonneg _
  nlinarith

/-- For distinct points `y` and `x` in the closed unit disk, the larger quadratic root
selects the intersection of the unit circle with the ray from `y` through `x`. -/
def rayToCircle (y x : closedBall (0 : ℂ) 1) (hxy : y ≠ x) : Circle where
  val := AffineMap.lineMap (y : ℂ) x (rayIntersectionParameter y x)
  property := mem_sphere_zero_iff_norm.2 (rayIntersectionPoint_norm_eq_one y x hxy)

variable (f : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) (hf : ∀ x, f x ≠ x)

/-- Composing the ray-to-circle construction with a fixed-point-free self-map of the disk gives a
continuous map to the boundary circle. -/
-- Proof sketch: `rayToCircle` is built from the canonical affine owner `AffineMap.lineMap`
-- together with the explicit quadratic parameter along the ray from `f x` through `x`. That
-- formula is continuous away from the diagonal, and `hf` removes the diagonal.
theorem continuous_rayToCircle_of_no_fixed_points :
    Continuous fun x : closedBall (0 : ℂ) 1 ↦ rayToCircle (f x) x (hf x) := by
  let d : closedBall (0 : ℂ) 1 → ℂ := fun x ↦ (x : ℂ) - f x
  let a : closedBall (0 : ℂ) 1 → ℝ := fun x ↦ ‖d x‖ ^ 2
  let b : closedBall (0 : ℂ) 1 → ℝ := fun x ↦ Complex.re (star (f x : ℂ) * d x)
  have hfcoe : Continuous fun x : closedBall (0 : ℂ) 1 ↦ (f x : ℂ) := by
    exact continuous_subtype_val.comp f.continuous
  have hd : Continuous d := by
    exact continuous_subtype_val.sub hfcoe
  have ha : Continuous a := by
    exact hd.norm.pow 2
  have hb : Continuous b := by
    -- The only nontrivial ingredient is taking the real part after multiplication.
    exact Complex.continuous_re.comp ((continuous_conj.comp hfcoe).mul hd)
  have hy : Continuous fun x : closedBall (0 : ℂ) 1 ↦ 1 - ‖(f x : ℂ)‖ ^ 2 := by
    exact continuous_const.sub ((continuous_norm.comp hfcoe).pow 2)
  have hdenom : ∀ x, a x ≠ 0 := by
    intro x
    -- Fixed-point freeness removes the diagonal, so division by `a x` is continuous.
    have hsub : d x ≠ 0 := by
      intro hzero
      apply hf x
      apply Subtype.ext
      exact (sub_eq_zero.mp hzero).symm
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hsub)
  have hparam : Continuous fun x : closedBall (0 : ℂ) 1 ↦ rayIntersectionParameter (f x) x := by
    -- The quadratic-formula parameter is built from continuous operations away from the diagonal.
    change Continuous fun x : closedBall (0 : ℂ) 1 ↦
      (-b x + Real.sqrt (b x ^ 2 + a x * (1 - ‖(f x : ℂ)‖ ^ 2))) / a x
    exact ((continuous_neg.comp hb).add ((hb.pow 2).add (ha.mul hy)).sqrt).div ha hdenom
  have hraw : Continuous fun x : closedBall (0 : ℂ) 1 ↦
      ((rayIntersectionParameter (f x) x : ℝ) : ℂ) * ((x : ℂ) - f x) + (f x : ℂ) := by
    -- Rewrite the affine line map as a complex affine combination to make continuity explicit.
    exact ((continuous_ofReal.comp hparam).mul hd).add hfcoe
  apply (continuous_induced_rng (f := fun z : Circle ↦ (z : ℂ))).2
  change Continuous fun x : closedBall (0 : ℂ) 1 ↦
    AffineMap.lineMap (f x : ℂ) (x : ℂ) (rayIntersectionParameter (f x) x)
  simpa only [AffineMap.lineMap_apply_module', Complex.real_smul] using hraw

/-- If the endpoint of the ray already lies on `S¹`, then the
explicit ray parameter is exactly `1`. -/
private theorem rayIntersectionParameter_eq_one_of_boundary (y x : closedBall (0 : ℂ) 1) (hxy : y ≠ x)
    (hx : ‖(x : ℂ)‖ = 1) :
    rayIntersectionParameter y x = 1 := by
  let d : ℂ := (x : ℂ) - y
  let a : ℝ := ‖d‖ ^ 2
  let b : ℝ := Complex.re (star (y : ℂ) * d)
  have hd_ne : d ≠ 0 := by
    -- Distinct points determine a genuine ray direction.
    intro hd
    apply hxy
    apply Subtype.ext
    have hd' : ((x : ℂ) - y) = 0 := by
      simpa [d] using hd
    exact (sub_eq_zero.mp hd').symm
  have ha_pos : 0 < a := by
    exact pow_pos (norm_pos_iff.mpr hd_ne) 2
  have hy_sq_le : ‖(y : ℂ)‖ ^ 2 ≤ 1 := by
    have hy_le : ‖(y : ℂ)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using y.2
    nlinarith [norm_nonneg (y : ℂ)]
  have hx_sq : ‖(x : ℂ)‖ ^ 2 = 1 := by
    nlinarith [hx]
  have hx_quad : ‖(x : ℂ)‖ ^ 2 = ‖(y : ℂ)‖ ^ 2 + 2 * b + a := by
    -- The same quadratic identity at `t = 1` records that the line map hits `x`.
    simpa [a, b, d] using lineMap_norm_sq_eq_quadratic y x 1
  have hy_gap_nonneg : 0 ≤ 1 - ‖(y : ℂ)‖ ^ 2 := by
    nlinarith [hy_sq_le]
  have hboundary : ‖(y : ℂ)‖ ^ 2 + 2 * b + a = 1 := by
    nlinarith [hx_sq, hx_quad]
  -- The boundary relation turns the quadratic-formula root into the endpoint parameter `1`.
  simpa [rayIntersectionParameter, a, b, d] using
    quadratic_formula_eq_one_of_boundary (‖(y : ℂ)‖ ^ 2) a b ha_pos.ne' ha_pos.le
      hy_gap_nonneg hboundary

/-- The ray from `y` through a distinct boundary point `x` meets the unit circle at `x`
when evaluated at the larger quadratic root. -/
theorem rayToCircle_coe_eq_of_norm_eq_one (y x : closedBall (0 : ℂ) 1) (hxy : y ≠ x)
    (hx : ‖(x : ℂ)‖ = 1) : (rayToCircle y x hxy : ℂ) = (x : ℂ) := by
  change AffineMap.lineMap (y : ℂ) x (rayIntersectionParameter y x) = (x : ℂ)
  rw [rayIntersectionParameter_eq_one_of_boundary y x hxy hx, AffineMap.lineMap_apply_one]

/-- A fixed-point-free self-map of the closed unit disk determines a
continuous map to the boundary circle `S¹` by sending `x` to the intersection of `S¹` with the
ray starting at `f x` and passing through `x`. -/
def diskRetractionOfNoFixedPoints : C(closedBall (0 : ℂ) 1, Circle) where
  toFun x := rayToCircle (f x) x (hf x)
  continuous_toFun := continuous_rayToCircle_of_no_fixed_points f hf

/-- The ray-intersection map associated to a fixed-point-free disk self-map is a retraction of the
boundary inclusion. -/
-- Proof sketch: for `z ∈ S¹`, the point `Circle.toClosedUnitDisk z` already lies on the unit
-- circle. The ray from `f z` through `z` therefore meets the boundary again exactly at `z`, so the
-- constructed map restricts to the identity on `S¹`. Apply extensionality for continuous maps.
theorem diskRetractionOfNoFixedPoints_comp_toClosedUnitDisk :
    (diskRetractionOfNoFixedPoints f hf).comp toClosedUnitDisk = ContinuousMap.id Circle := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change (rayToCircle (f (toClosedUnitDisk z)) (toClosedUnitDisk z)
    (hf (toClosedUnitDisk z)) : ℂ) = (z : ℂ)
  have hz : ‖((toClosedUnitDisk z : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := by
    rw [toClosedUnitDisk_apply, norm_coe]
  rw [rayToCircle_coe_eq_of_norm_eq_one _ _ _ hz, toClosedUnitDisk_apply]

end Circle
