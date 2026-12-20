/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.StrongConvex.Seminorm
public import ReasLib.Analysis.Convex.StrongConvex
public import ReasLib.Analysis.Convex.FirstOrder.Gradient
public import ReasLib.Analysis.InnerProductSpace.MonotoneOperator
import ReasLib.Analysis.Calculus.Gradient
import ReasLib.Analysis.Convex.Optimality
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# First-order conditions for strong convexity

A gradient at a feasible point gives an affine lower bound with a quadratic
correction. The correction uses the squared distance measured by the norm or
by the seminorm in the strong convexity hypothesis. Adding the two bounds with
the points exchanged yields a lower bound on the gradient-difference pairing.

On an open convex differentiability domain, uniform quadratic lower support
with a positive modulus characterizes strong convexity. Strong monotonicity
of the gradient also characterizes strong convexity on convex subsets of an
open differentiability domain. For whole-space objectives, a zero gradient
gives a minimizer and the corresponding quadratic growth bound.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 2.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming*, Chapter 1.
-/

public section

noncomputable section

open scoped Gradient

universe u

section InnerProduct

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable {p : Seminorm ℝ E} {μ : ℝ} {Q : Set E} {f : E → ℝ}

omit [CompleteSpace E] in
/-- Subtracting the fixed quadratic correction from the restriction of
`f` to the segment from `x` to `y` produces a convex one-variable function on `[0,1]`. -/
-- Proof sketch: apply the strong-convexity inequality to two points on the segment, rewrite the
-- segment difference as `(s - t) • (y - x)`, and absorb the correction with the scalar identity
-- for weighted squares.
private lemma strongConvexOnWith_segment_aux_convexOn
    (hf : StrongConvexOnWith p μ Q f) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun t ↦
        f (AffineMap.lineMap x y t) - ((μ / 2) * (p (y - x)) ^ (2 : ℕ)) * t ^ (2 : ℕ)) := by
  refine ⟨convex_Icc (0 : ℝ) 1, ?_⟩
  intro s hs t ht a b ha hb hab
  let seg : ℝ → E := AffineMap.lineMap x y
  let c : ℝ := (μ / 2) * (p (y - x)) ^ (2 : ℕ)
  have hseg_maps : Set.MapsTo seg (Set.Icc (0 : ℝ) 1) Q := hf.1.mapsTo_lineMap hx hy
  have hsQ : seg s ∈ Q := hseg_maps hs
  have htQ : seg t ∈ Q := hseg_maps ht
  have hstrong := hf.2.2 hsQ htQ ha hb hab
  have hseg_combo : seg (a * s + b * t) = a • seg s + b • seg t := by
    obtain rfl := eq_sub_of_add_eq hab
    simp [seg, AffineMap.lineMap_apply_module, smul_add, add_smul, smul_smul]
    module
  have hseg_sub : seg s - seg t = (s - t) • (y - x) := by
    simp [seg, AffineMap.lineMap_apply_module', sub_eq_add_neg]
    module
  have hpseg :
      (p (seg s - seg t)) ^ (2 : ℕ) = (s - t) ^ (2 : ℕ) * (p (y - x)) ^ (2 : ℕ) := by
    rw [hseg_sub, map_smul_eq_mul]
    rw [Real.norm_eq_abs, mul_pow, sq_abs]
  -- The quadratic correction is chosen so that the strong-convexity penalty becomes exactly the
  -- missing Jensen correction for `t ↦ c * t^2`.
  calc
    f (AffineMap.lineMap x y (a * s + b * t)) - c * (a * s + b * t) ^ (2 : ℕ)
        = f (seg (a * s + b * t)) - c * (a * s + b * t) ^ (2 : ℕ) := by
            rfl
    _ = f (a • seg s + b • seg t) - c * (a * s + b * t) ^ (2 : ℕ) := by
          rw [hseg_combo]
    _ ≤ a • f (seg s) + b • f (seg t) -
          a * b * ((μ / 2) * (p (seg s - seg t)) ^ (2 : ℕ)) -
          c * (a * s + b * t) ^ (2 : ℕ) := by
            gcongr
    _ = a * f (seg s) + b * f (seg t) -
          a * b * (c * (s - t) ^ (2 : ℕ)) -
          c * (a * s + b * t) ^ (2 : ℕ) := by
            rw [hpseg]
            simp [c, mul_assoc, mul_left_comm, mul_comm]
    _ = a * (f (seg s) - c * s ^ (2 : ℕ)) + b * (f (seg t) - c * t ^ (2 : ℕ)) := by
          obtain rfl := eq_sub_of_add_eq hab
          ring
    _ = a • (f (seg s) - c * s ^ (2 : ℕ)) + b • (f (seg t) - c * t ^ (2 : ℕ)) := by
          simp [smul_eq_mul]

/-- If `f` is strongly convex on `Q` and is ambiently differentiable at the base point `x ∈ Q`,
then the tangent plane at `x` is a quadratic lower bound on `Q`. -/
-- Proof sketch: restrict the strong-convexity inequality to the segment
-- `((1 - t) • x + t • y)`, subtract the fixed quadratic correction to get a convex auxiliary
-- function on `[0,1]`, and apply the convex lower-tangent inequality at `t = 0`.
theorem StrongConvexOnWith.lower_tangent_quadratic
    (hf : StrongConvexOnWith p μ Q f) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q)
    (hgrad : HasGradientAt f (∇ f x) x) :
    f y ≥ f x + inner ℝ (∇ f x) (y - x) + (μ / 2) * (p (y - x)) ^ 2 := by
  let seg : ℝ → E := AffineMap.lineMap x y
  let c : ℝ := (μ / 2) * (p (y - x)) ^ (2 : ℕ)
  let φ : ℝ → ℝ := fun t ↦ f (seg t) - c * t ^ (2 : ℕ)
  have hseg_maps : Set.MapsTo seg (Set.Icc (0 : ℝ) 1) Q := hf.1.mapsTo_lineMap hx hy
  -- The corrected restriction to the segment is convex on `[0,1]`.
  have hφ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
    simpa [φ, seg, c] using strongConvexOnWith_segment_aux_convexOn hf hx hy
  have hcomp_deriv :
      HasDerivWithinAt (fun t : ℝ ↦ f (seg t)) (inner ℝ (∇ f x) (y - x))
        (Set.Icc (0 : ℝ) 1) 0 := by
    -- Compose the ambient derivative of `f` at `x` with the segment parameterization.
    exact
      hgrad.hasFDerivAt.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (0 : ℝ)
        AffineMap.hasDerivWithinAt_lineMap hseg_maps (AffineMap.lineMap_apply_zero x y).symm
  have hquad_deriv :
      HasDerivWithinAt (fun t : ℝ ↦ c * t ^ (2 : ℕ)) 0 (Set.Icc (0 : ℝ) 1) 0 := by
    -- The quadratic correction has zero derivative at the left endpoint.
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul c).hasDerivWithinAt
  have hφ_deriv :
      HasDerivWithinAt φ (inner ℝ (∇ f x) (y - x)) (Set.Icc (0 : ℝ) 1) 0 := by
    simpa only [φ, Pi.sub_apply, Pi.sub_def, sub_zero] using hcomp_deriv.sub hquad_deriv
  have hφ_grad :
      HasGradientWithinAt φ (inner ℝ (∇ f x) (y - x)) (Set.Icc (0 : ℝ) 1) 0 := by
    rw [hasGradientWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_iff_hasDerivWithinAt,
      InnerProductSpace.toDual_apply_apply, Real.inner_apply, mul_one]
    exact hφ_deriv
  have htangent :=
    hφ_conv.lower_tangent_plane_of_hasGradientWithinAt (0 : ℝ) (by simp)
      (inner ℝ (∇ f x) (y - x)) hφ_grad 1 (by simp)
  have hφ0 : φ 0 = f x := by
    simp [φ, seg, c]
  have hφ1 : φ 1 = f y - c := by
    simp [φ, seg, c]
  have hinner_one :
      inner ℝ (inner ℝ (∇ f x) (y - x)) (1 : ℝ) = inner ℝ (∇ f x) (y - x) := by
    have hmul : inner ℝ (inner ℝ (∇ f x) (y - x)) (1 : ℝ) =
        (1 : ℝ) * inner ℝ (∇ f x) (y - x) := by
      exact RCLike.inner_apply _ _
    simpa using hmul
  have htangent' : f y - c ≥ f x + inner ℝ (∇ f x) (y - x) := by
    simpa [hφ0, hφ1, hinner_one] using htangent
  have hresult : f y ≥ f x + inner ℝ (∇ f x) (y - x) + c := by
    linarith
  simpa [c] using hresult

/-- For a seminorm-strongly convex function on `Q`, the tangent plane from an explicit
ambient gradient at a feasible point is a quadratic lower bound on `Q`. -/
-- Proof sketch: rewrite the canonical gradient `∇ f x` appearing in
-- `lower_tangent_quadratic` using `hgrad.gradient`.
theorem StrongConvexOnWith.lower_tangent_quadratic_of_hasGradientAt
    (hf : StrongConvexOnWith p μ Q f) {x y g : E} (hx : x ∈ Q) (hy : y ∈ Q)
    (hgrad : HasGradientAt f g x) :
    f y ≥ f x + inner ℝ g (y - x) + (μ / 2) * (p (y - x)) ^ 2 := by
  -- Replace the canonical gradient by the explicit witness supplied by `HasGradientAt`.
  simpa [hgrad.gradient] using
    (StrongConvexOnWith.lower_tangent_quadratic hf hx hy
      (by simpa [hgrad.gradient] using hgrad))

/-- For a strongly convex function on `Q`, the tangent plane from an explicit ambient gradient
at a feasible point gives a lower bound with the ambient norm squared and coefficient `μ / 2`. -/
theorem StrongConvexOn.lower_tangent_quadratic_of_hasGradientAt
    (hf : StrongConvexOn Q μ f) {x y g : E} (hx : x ∈ Q) (hy : y ∈ Q)
    (hgrad : HasGradientAt f g x) :
    f y ≥ f x + inner ℝ g (y - x) + (μ / 2) * ‖y - x‖ ^ (2 : ℕ) := by
  simpa only [InnerProductSpace.toDual_apply_apply] using
    hf.firstOrder_of_hasFDerivAt hgrad.hasFDerivAt hx hy

/-- A function differentiable on an open convex set is strongly convex there with some
positive modulus if and only if its ambient gradient gives a quadratic lower support
at every base point, with a common positive modulus `c` and quadratic coefficient `c / 2`. -/
theorem exists_strongConvexOn_iff_ge_gradient_inner_sub_add_sq
    {S : Set E} {f : E → ℝ} (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hf : DifferentiableOn ℝ f S) :
    (∃ c > 0, StrongConvexOn S c f) ↔
      ∃ c > 0, ∀ x ∈ S, ∀ y ∈ S,
        f y ≥ f x + inner ℝ (gradient f x) (y - x) + (c / 2) * ‖y - x‖ ^ (2 : ℕ) := by
  have hgrad (x : E) (hx : x ∈ S) : HasGradientAt f (gradient f x) x :=
    ((hf x hx).differentiableAt (hS_open.mem_nhds hx)).hasGradientAt
  constructor
  · rintro ⟨c, hc, hstrong⟩
    exact ⟨c, hc, fun x hx y hy ↦
      hstrong.lower_tangent_quadratic_of_hasGradientAt hx hy (hgrad x hx)⟩
  · rintro ⟨c, hc, hsupport⟩
    refine ⟨c, hc, (strongConvexOn_iff_monotone_fderiv hS_convex
      (fun x hx ↦ (hgrad x hx).hasFDerivAt)).2 ?_⟩
    intro x hx y hy
    have hxy := hsupport x hx y hy
    have hyx := hsupport y hy x hx
    rw [← neg_sub x y, norm_neg, inner_neg_right] at hxy
    simp only [sub_apply, InnerProductSpace.toDual_apply_apply]
    linarith

/-- A function differentiable on an open set `D` is strongly convex with some positive
modulus on a convex subset `S` exactly when its ambient gradient restricted to `S` is
strongly monotone. The same modulus times the squared distance is a lower bound
for the pairing of each gradient difference with the corresponding displacement. -/
theorem exists_strongConvexOn_iff_innerStrongMonotoneOn_gradient
    {D S : Set E} {f : E → ℝ} (hD_open : IsOpen D) (hSD : S ⊆ D)
    (hS_convex : Convex ℝ S) (hf : DifferentiableOn ℝ f D) :
    (∃ c > 0, StrongConvexOn S c f) ↔
      InnerStrongMonotoneOn (fun x : S ↦ gradient f x) Set.univ := by
  have hgrad (x : E) (hx : x ∈ S) : HasGradientAt f (gradient f x) x :=
    ((hf x (hSD hx)).differentiableAt (hD_open.mem_nhds (hSD hx))).hasGradientAt
  have hcriterion (c : ℝ) := strongConvexOn_iff_monotone_fderiv (m := c) hS_convex
    (fun x hx ↦ (hgrad x hx).hasFDerivAt)
  rw [innerStrongMonotoneOn_iff]
  constructor
  · rintro ⟨c, hc, hstrong⟩
    refine ⟨c, hc, ?_⟩
    intro x y _ _
    simpa only [sub_apply, InnerProductSpace.toDual_apply_apply,
      inner_sub_left] using (hcriterion c).1 hstrong x x.property y y.property
  · rintro ⟨c, hc, hmono⟩
    refine ⟨c, hc, (hcriterion c).2 ?_⟩
    intro x hx y hy
    simpa only [sub_apply, InnerProductSpace.toDual_apply_apply,
      inner_sub_left] using hmono (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (Set.mem_univ _) (Set.mem_univ _)

/-- For a function that is `μ`-strongly convex on the whole space with respect to `p` and
differentiable at `x` and `y`, the gradient-displacement pairing is at least `μ` times
the squared `p`-distance between the points. -/
-- Proof sketch: apply `lower_tangent_quadratic_of_hasGradientAt` at `(x, y)` and `(y, x)`, add the
-- two inequalities, and simplify the linear terms.
theorem StrongConvexOnWith.mul_seminorm_sub_sq_le_inner_gradient_sub
    (hf_strong : StrongConvexOnWith p μ Set.univ f)
    (x y : E) (hx : DifferentiableAt ℝ f x) (hy : DifferentiableAt ℝ f y) :
    μ * (p (x - y)) ^ 2 ≤ inner ℝ (∇ f x - ∇ f y) (x - y) := by
  -- Apply the lower tangent inequality at both endpoint orders.
  have hxy :=
    StrongConvexOnWith.lower_tangent_quadratic_of_hasGradientAt (hf := hf_strong)
      (x := x) (y := y) (g := ∇ f x) (by trivial) (by trivial) hx.hasGradientAt
  have hyx :=
    StrongConvexOnWith.lower_tangent_quadratic_of_hasGradientAt (hf := hf_strong)
      (x := y) (y := x) (g := ∇ f y) (by trivial) (by trivial) hy.hasGradientAt
  -- Rewrite the seminorm term from `p (y - x)` back to `p (x - y)` before adding.
  have hp_rev : p (y - x) = p (x - y) := by
    rw [← neg_sub x y, map_neg_eq_map]
  rw [hp_rev] at hxy
  have hsum :
      μ * (p (x - y)) ^ 2 ≤
        -(inner ℝ (∇ f x) (y - x) + inner ℝ (∇ f y) (x - y)) := by
    nlinarith [hxy, hyx]
  -- Rewrite the sum of the two linear terms as the single gradient pairing.
  have hpair :
      -(inner ℝ (∇ f x) (y - x) + inner ℝ (∇ f y) (x - y)) =
        inner ℝ (∇ f x - ∇ f y) (x - y) := by
    calc
      -(inner ℝ (∇ f x) (y - x) + inner ℝ (∇ f y) (x - y))
          = inner ℝ (∇ f x) (x - y) - inner ℝ (∇ f y) (x - y) := by
              have hxswap : inner ℝ (∇ f x) (y - x) = -inner ℝ (∇ f x) (x - y) := by
                have hvec : y - x = -(x - y) := by
                  abel
                rw [hvec, inner_neg_right]
              rw [hxswap]
              ring
      _ = inner ℝ (∇ f x - ∇ f y) (x - y) := by
            rw [inner_sub_left]
  -- The linear terms collapse to the single gradient pairing.
  rwa [hpair] at hsum

namespace StrongConvexOnWith

/-- A zero gradient witness for a whole-space objective strongly convex with respect to
a seminorm implies that the point is a global minimizer. -/
theorem isMinOn_of_hasGradientAt_zero
    (hf : StrongConvexOnWith p μ Set.univ f) {xStar : E}
    (hgrad : HasGradientAt f 0 xStar) :
    IsMinOn f Set.univ xStar := by
  refine
    (hf.convexOn.isMinOn_iff_variational_inequality_of_hasGradientAt (by simp) hgrad).2 ?_
  intro x hx
  simp

/-- A whole-space objective strongly convex with modulus `μ` with respect to `p` grows
by at least `(μ / 2) * (p (x - xStar)) ^ 2` from a point with zero gradient to any `x`. -/
theorem quadratic_growth_of_hasGradientAt_zero
    (hf : StrongConvexOnWith p μ Set.univ f) {xStar x : E}
    (hgrad : HasGradientAt f 0 xStar) :
    f x ≥ f xStar + (μ / 2) * (p (x - xStar)) ^ (2 : ℕ) := by
  exact
    hf.quadratic_growth_of_isMinOn_of_mem
      (by simp)
      (hf.isMinOn_of_hasGradientAt_zero hgrad)
      x
      (by simp)

/-- A whole-space objective strongly convex with modulus `μ` with respect to `p` satisfies
the seminorm quadratic-growth bound from a differentiable point where `∇ f xStar = 0`. -/
theorem quadratic_growth_of_gradient_eq_zero
    (hf : StrongConvexOnWith p μ Set.univ f) {xStar x : E}
    (hdiff : DifferentiableAt ℝ f xStar) (hgrad : ∇ f xStar = 0) :
    f x ≥ f xStar + (μ / 2) * (p (x - xStar)) ^ (2 : ℕ) := by
  exact
    hf.quadratic_growth_of_hasGradientAt_zero
      ((hasGradientAt_zero_iff_gradient_eq_zero hdiff).2 hgrad)

/-- If a whole-space objective is strongly convex with modulus `μ` in the ambient norm,
it grows by at least `(μ / 2) * ‖x - xStar‖ ^ 2` from any differentiable point with vanishing
gradient to any `x`. -/
theorem norm_quadratic_growth_of_gradient_eq_zero
    (hf : StrongConvexOnWith (normSeminorm ℝ E) μ Set.univ f) {xStar x : E}
    (hdiff : DifferentiableAt ℝ f xStar) (hgrad : ∇ f xStar = 0) :
    f x ≥ f xStar + (μ / 2) * ‖x - xStar‖ ^ (2 : ℕ) := by
  simpa using
    (StrongConvexOnWith.quadratic_growth_of_gradient_eq_zero
      (p := normSeminorm ℝ E) hf hdiff hgrad)

end StrongConvexOnWith

end InnerProduct
