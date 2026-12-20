/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FirstOrder
public import ReasLib.Analysis.Convex.FirstOrder.Gradient
public import ReasLib.Analysis.Calculus.Gradient.Monotonicity
public import ReasLib.Analysis.Calculus.Gradient.LineDeriv
public import ReasLib.LinearAlgebra.AffineMap
public import ReasLib.Analysis.Convex.UniformConvexity
public import ReasLib.Analysis.InnerProductSpace.MonotoneOperator
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convexity and monotonicity of the gradient

A differentiable real-valued function on a convex set is convex exactly when
its gradient is monotone. Strict convexity corresponds to strictly positive
pairings of gradient differences with displacements between distinct points.
These criteria give lower tangent bounds and monotonicity of derivatives along
segments. The module also proves a convexity criterion for within-set gradients
and a power-type uniform convexity bound from a quantitative pairing inequality.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Section 1.3.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Chapters 2 and 4.
-/

public section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `J` is Fréchet differentiable on a convex set `C` and its gradient is monotone
there, the derivative of its restriction to any segment in `C` is monotone on `(0, 1)`. -/
lemma monotoneOn_deriv_lineMap_of_gradientMonotoneOn
    (J : H → ℝ) {C : Set H} (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x)
    (hmono : GradientMonotoneOn J C) {x y : H} (hx : x ∈ C) (hy : y ∈ C) :
    MonotoneOn (deriv (fun t : ℝ ↦ J (AffineMap.lineMap x y t))) (Set.Ioo (0 : ℝ) 1) := by
  rw [gradientMonotoneOn_iff] at hmono
  intro t₁ ht₁ t₂ ht₂ ht12
  rcases eq_or_lt_of_le ht12 with rfl | ht12
  · exact le_rfl
  · -- Compare the gradients at the two points of the segment and rewrite the result in 1D.
    have hz₁ : AffineMap.lineMap x y t₁ ∈ C := hC.lineMap_mem hx hy ⟨ht₁.1.le, ht₁.2.le⟩
    have hz₂ : AffineMap.lineMap x y t₂ ∈ C := hC.lineMap_mem hx hy ⟨ht₂.1.le, ht₂.2.le⟩
    have hsegment :
        0 ≤ inner ℝ (gradient J (AffineMap.lineMap x y t₂) - gradient J (AffineMap.lineMap x y t₁))
          (AffineMap.lineMap x y t₂ - AffineMap.lineMap x y t₁) := by
      exact hmono hz₂ hz₁
    have hsegment' := hsegment
    rw [AffineMap.lineMap_sub_lineMap, inner_smul_right, inner_sub_left] at hsegment'
    have hdiffInner :
        0 ≤
          inner ℝ (gradient J (AffineMap.lineMap x y t₂)) (y - x) -
            inner ℝ (gradient J (AffineMap.lineMap x y t₁)) (y - x) := by
      exact nonneg_of_mul_nonneg_right hsegment' (sub_pos.mpr ht12)
    have hdiff :
        0 ≤
          deriv (fun t : ℝ ↦ J (AffineMap.lineMap x y t)) t₂ -
            deriv (fun t : ℝ ↦ J (AffineMap.lineMap x y t)) t₁ := by
      simpa [deriv_lineMap_eq_inner_gradient J x y t₂ (hJ _ hz₂),
        deriv_lineMap_eq_inner_gradient J x y t₁ (hJ _ hz₁)] using hdiffInner
    exact sub_nonneg.mp hdiff

/-- If `J` is Fréchet differentiable on a convex set `C` and its gradient is strictly
monotone there, the derivative of its restriction to a segment with distinct endpoints
in `C` is strictly monotone on `(0, 1)`. -/
lemma strictMonoOn_deriv_lineMap_of_gradientStrictMonotoneOn
    (J : H → ℝ) {C : Set H} (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x)
    (hmono : GradientStrictMonotoneOn J C) {x y : H} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    StrictMonoOn (deriv (fun t : ℝ ↦ J (AffineMap.lineMap x y t))) (Set.Ioo (0 : ℝ) 1) := by
  rw [gradientStrictMonotoneOn_iff] at hmono
  intro t₁ ht₁ t₂ ht₂ ht12
  -- Compare the strict gradient monotonicity inequality with the positive segment factor.
  have hz₁ : AffineMap.lineMap x y t₁ ∈ C := hC.lineMap_mem hx hy ⟨ht₁.1.le, ht₁.2.le⟩
  have hz₂ : AffineMap.lineMap x y t₂ ∈ C := hC.lineMap_mem hx hy ⟨ht₂.1.le, ht₂.2.le⟩
  have hlineNe : AffineMap.lineMap x y t₁ ≠ AffineMap.lineMap x y t₂ := by
    intro hEq
    exact ht12.ne <| (AffineMap.lineMap_injective (k := ℝ) hxy) hEq
  have hsegment :
      0 < inner ℝ (gradient J (AffineMap.lineMap x y t₂) - gradient J (AffineMap.lineMap x y t₁))
        (AffineMap.lineMap x y t₂ - AffineMap.lineMap x y t₁) := by
    exact hmono hz₂ hz₁ hlineNe.symm
  have hsegment' := hsegment
  rw [AffineMap.lineMap_sub_lineMap, inner_smul_right, inner_sub_left] at hsegment'
  have hdiffInner :
      0 <
        inner ℝ (gradient J (AffineMap.lineMap x y t₂)) (y - x) -
          inner ℝ (gradient J (AffineMap.lineMap x y t₁)) (y - x) := by
    exact pos_of_mul_pos_right hsegment' (sub_pos.mpr ht12).le
  have hdiff :
      0 <
        deriv (fun t : ℝ ↦ J (AffineMap.lineMap x y t)) t₂ -
          deriv (fun t : ℝ ↦ J (AffineMap.lineMap x y t)) t₁ := by
    simpa [deriv_lineMap_eq_inner_gradient J x y t₂ (hJ _ hz₂),
      deriv_lineMap_eq_inner_gradient J x y t₁ (hJ _ hz₁)] using hdiffInner
  exact sub_pos.mp hdiff

/-- A real-valued function `J` that is Fréchet differentiable on a convex set `C` is convex
there if and only if the inner product of each gradient difference with the corresponding
point displacement is nonnegative. -/
theorem convexOn_iff_inner_gradient_sub_nonneg (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x) :
    ConvexOn ℝ C J ↔
      ∀ ⦃f1 f2 : H⦄, f1 ∈ C → f2 ∈ C →
        0 ≤ inner ℝ (gradient J f1 - gradient J f2) (f1 - f2) := by
  refine (convexOn_iff_monotone_fderiv hC (fun x hx ↦ (hJ x hx).hasFDerivAt)).trans ?_
  constructor
  · intro h f₁ f₂ hf₁ hf₂
    simpa only [inner_sub_left, inner_gradient_left, sub_apply] using h f₁ hf₁ f₂ hf₂
  · intro h f₁ hf₁ f₂ hf₂
    simpa only [inner_sub_left, inner_gradient_left, sub_apply] using h hf₁ hf₂

/-- A real-valued function that is Fréchet differentiable on a convex set is convex there
if and only if its gradient is monotone on that set. -/
theorem convexOn_iff_gradientMonotoneOn (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x) :
    ConvexOn ℝ C J ↔ GradientMonotoneOn J C := by
  simpa only [gradientMonotoneOn_iff] using convexOn_iff_inner_gradient_sub_nonneg J hC hJ

/-- A real-valued function `J` that is Fréchet differentiable on a convex set `C` is strictly
convex there if and only if the gradient difference pairs positively with the point
displacement for all distinct points in `C`. -/
theorem strictConvexOn_iff_inner_gradient_sub_pos (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x) :
    StrictConvexOn ℝ C J ↔
      ∀ ⦃f1 f2 : H⦄, f1 ∈ C → f2 ∈ C → f1 ≠ f2 →
        0 < inner ℝ (gradient J f1 - gradient J f2) (f1 - f2) := by
  refine (strictConvexOn_iff_strictMono_fderiv hC (fun x hx ↦ (hJ x hx).hasFDerivAt)).trans ?_
  constructor
  · intro h f₁ f₂ hf₁ hf₂ hne
    simpa only [inner_sub_left, inner_gradient_left, sub_apply] using h f₁ hf₁ f₂ hf₂ hne
  · intro h f₁ hf₁ f₂ hf₂ hne
    simpa only [inner_sub_left, inner_gradient_left, sub_apply] using h hf₁ hf₂ hne

/-- A real-valued function that is Fréchet differentiable on a convex set is strictly convex
there if and only if its gradient is strictly monotone on that set. -/
theorem strictConvexOn_iff_gradientStrictMonotoneOn (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x) :
    StrictConvexOn ℝ C J ↔ GradientStrictMonotoneOn J C := by
  simpa only [gradientStrictMonotoneOn_iff] using strictConvexOn_iff_inner_gradient_sub_pos J hC hJ

/-- A monotone ambient gradient on a convex set gives an affine lower support at
every feasible base point when the function is Fréchet differentiable at each feasible point. -/
theorem GradientMonotoneOn.lower_tangent_plane {f : H → ℝ} {S : Set H}
    (hmono : GradientMonotoneOn f S) (hS : Convex ℝ S)
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x) {x y : H} (hx : x ∈ S) (hy : y ∈ S) :
    f y ≥ f x + inner ℝ (gradient f x) (y - x) := by
  have hconv := (convexOn_iff_gradientMonotoneOn f hS hf).2 hmono
  simpa only [InnerProductSpace.toDual_apply_apply] using
    hconv.firstOrder_of_hasFDerivAt (hf x hx).hasGradientAt.hasFDerivAt hx hy

/-- A strictly monotone ambient gradient on a convex set gives strict affine lower support
at distinct feasible points when the function is Fréchet differentiable at each feasible point. -/
theorem GradientStrictMonotoneOn.strict_lower_tangent_plane {f : H → ℝ} {S : Set H}
    (hmono : GradientStrictMonotoneOn f S) (hS : Convex ℝ S)
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x) {x y : H}
    (hx : x ∈ S) (hy : y ∈ S) (hyx : y ≠ x) :
    f y > f x + inner ℝ (gradient f x) (y - x) := by
  have hstrict := (strictConvexOn_iff_gradientStrictMonotoneOn f hS hf).2 hmono
  exact hstrict.gradient_support_of_differentiableAt (hf x hx) hx hy hyx

/-- A function differentiable on an open set `D` is convex on a convex subset `S` exactly
when its ambient gradient, restricted to the subtype `S`, is monotone. -/
theorem convexOn_iff_innerMonotoneOn_gradient {D S : Set H} {f : H → ℝ}
    (hD_open : IsOpen D) (hSD : S ⊆ D) (hS_convex : Convex ℝ S)
    (hf : DifferentiableOn ℝ f D) :
    ConvexOn ℝ S f ↔ InnerMonotoneOn (fun x : S ↦ gradient f x) Set.univ := by
  have hdiff (x : H) (hx : x ∈ S) : DifferentiableAt ℝ f x :=
    (hf x (hSD hx)).differentiableAt (hD_open.mem_nhds (hSD hx))
  refine (convexOn_iff_gradientMonotoneOn f hS_convex hdiff).trans ?_
  rw [gradientMonotoneOn_iff, innerMonotoneOn_iff]
  constructor
  · intro h x y _ _
    exact h x.property y.property
  · intro h x y hx hy
    exact h (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (Set.mem_univ _) (Set.mem_univ _)

/-- A function differentiable on an open set `D` is strictly convex on a convex subset
`S` exactly when its ambient gradient is strictly monotone on the subtype `S`. -/
theorem strictConvexOn_iff_innerStrictMonotoneOn_gradient {D S : Set H} {f : H → ℝ}
    (hD_open : IsOpen D) (hSD : S ⊆ D) (hS_convex : Convex ℝ S)
    (hf : DifferentiableOn ℝ f D) :
    StrictConvexOn ℝ S f ↔ InnerStrictMonotoneOn (fun x : S ↦ gradient f x) Set.univ := by
  have hdiff (x : H) (hx : x ∈ S) : DifferentiableAt ℝ f x :=
    (hf x (hSD hx)).differentiableAt (hD_open.mem_nhds (hSD hx))
  refine (strictConvexOn_iff_gradientStrictMonotoneOn f hS_convex hdiff).trans ?_
  rw [gradientStrictMonotoneOn_iff, innerStrictMonotoneOn_iff]
  constructor
  · intro h x y _ _ hxy
    exact h x.property y.property (fun heq ↦ hxy (Subtype.ext heq))
  · intro h x y hx hy hxy
    exact h (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (Set.mem_univ _) (Set.mem_univ _)
      (fun heq ↦ hxy (congrArg Subtype.val heq))

/-- For a real-valued function Fréchet differentiable on a convex set, convexity is equivalent
to nonnegative gradient-difference pairings for all pairs of points, and strict convexity
is equivalent to positive pairings for distinct points. -/
theorem convexAndStrictConvexOn_iff_gradientMonotonicityOn (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x) :
    (ConvexOn ℝ C J ↔
      ∀ ⦃f1 f2 : H⦄, f1 ∈ C → f2 ∈ C →
        0 ≤ inner ℝ (gradient J f1 - gradient J f2) (f1 - f2)) ∧
      (StrictConvexOn ℝ C J ↔
        ∀ ⦃f1 f2 : H⦄, f1 ∈ C → f2 ∈ C → f1 ≠ f2 →
          0 < inner ℝ (gradient J f1 - gradient J f2) (f1 - f2)) := by
  exact ⟨convexOn_iff_inner_gradient_sub_nonneg J hC hJ,
    strictConvexOn_iff_inner_gradient_sub_pos J hC hJ⟩

section

open AffineMap InnerProductSpace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Q : Set E} {f : E → ℝ}

namespace ConvexOn

/-- A convex function with within-set differentiability on `Q` has monotone within-set gradient on
that set. -/
-- Proof sketch: apply the first-order convexity inequality on `Q` at `x` and at `y`, expressed
-- with `gradientWithin f Q x` and `gradientWithin f Q y`, and add the two inequalities.
theorem gradient_monotone
    (hf_conv : ConvexOn ℝ Q f)
    (hf_diff : DifferentiableOn ℝ f Q) :
    GradientWithinMonotoneOn Q f := by
  refine fun {x} ↦ ?_
  refine fun {y} ↦ ?_
  intro hx hy
  -- Compare the two tangent-plane inequalities based at `x` and `y`.
  have hxy := hf_conv.lower_tangent_plane x hx (hf_diff x hx) y hy
  have hyx := hf_conv.lower_tangent_plane y hy (hf_diff y hy) x hx
  have hsum :
      inner ℝ (gradientWithin f Q x) (y - x) + inner ℝ (gradientWithin f Q y) (x - y) ≤ 0 := by
    linarith
  -- Normalize the sum into the monotonicity pairing.
  have hrewrite :
      inner ℝ (gradientWithin f Q x - gradientWithin f Q y) (x - y) =
        -(inner ℝ (gradientWithin f Q x) (y - x) + inner ℝ (gradientWithin f Q y) (x - y)) := by
    have hxswap :
        inner ℝ (gradientWithin f Q x) (x - y) = -inner ℝ (gradientWithin f Q x) (y - x) := by
      calc
        inner ℝ (gradientWithin f Q x) (x - y) = inner ℝ (gradientWithin f Q x) (-(y - x)) := by
                congr 2
                abel
        _ = -inner ℝ (gradientWithin f Q x) (y - x) := by rw [inner_neg_right]
    calc
      inner ℝ (gradientWithin f Q x - gradientWithin f Q y) (x - y)
          = inner ℝ (gradientWithin f Q x) (x - y) - inner ℝ (gradientWithin f Q y) (x - y) := by
              rw [inner_sub_left]
      _ = -(inner ℝ (gradientWithin f Q x) (y - x)) - inner ℝ (gradientWithin f Q y) (x - y) := by
            rw [hxswap]
      _ = -(inner ℝ (gradientWithin f Q x) (y - x) + inner ℝ (gradientWithin f Q y) (x - y)) := by
            ring
  rw [hrewrite]
  linarith

/-- Gradient monotonicity on a convex set forces convexity of a within-set differentiable function
there. -/
-- The segment mean-value identity and gradient monotonicity give the lower tangent inequality,
-- which characterizes convexity.
theorem of_gradientWithin_monotone
    (hQ : Convex ℝ Q)
    (hf_diff : DifferentiableOn ℝ f Q)
    (hmono : GradientWithinMonotoneOn Q f) :
    ConvexOn ℝ Q f := by
  refine (convexOn_iff_lower_tangent_plane hQ hf_diff).2 ?_
  refine fun {x} ↦ ?_
  intro hx
  refine fun {y} ↦ ?_
  intro hy
  -- Move from the segment to a single mean-value point on that segment.
  have hmvt :
      ∃ z ∈ segment ℝ x y, f y - f x = inner ℝ (gradientWithin f Q z) (y - x) := by
    rcases domain_mvt
        (fun z hz ↦ (hf_diff z hz).hasGradientWithinAt.hasFDerivWithinAt)
        hQ hx hy with ⟨z, hz, hEq⟩
    refine ⟨z, hz, ?_⟩
    simpa [toDual_apply_apply] using hEq
  rcases hmvt with ⟨z, hzseg, hEq⟩
  rw [segment_eq_image_lineMap] at hzseg
  rcases hzseg with ⟨t, ht, rfl⟩
  have hline_mem : lineMap x y t ∈ Q := hQ.mapsTo_lineMap hx hy ht
  -- Use monotonicity between the segment point and the left endpoint to compare directional
  -- derivatives along `y - x`.
  have hinner_mono :
      0 ≤ inner ℝ (gradientWithin f Q (lineMap x y t) - gradientWithin f Q x) (y - x) := by
    have hseg :
        0 ≤ inner ℝ (gradientWithin f Q (lineMap x y t) - gradientWithin f Q x) (lineMap x y t - x) := by
      exact hmono hline_mem hx
    by_cases ht0 : t = 0
    · subst ht0
      simp
    · have htne : 0 ≠ t := by
        simpa [eq_comm] using ht0
      have htpos : 0 < t := lt_of_le_of_ne ht.1 htne
      have hline : lineMap x y t - x = t • (y - x) := by
        simpa only [vsub_eq_sub] using lineMap_vsub_left x y t
      rw [hline, real_inner_smul_right] at hseg
      exact (mul_nonneg_iff_of_pos_left htpos).mp hseg
  -- Translate the mean-value identity into the lower tangent inequality at `x`.
  have hcompare :
      0 ≤ inner ℝ (gradientWithin f Q (lineMap x y t)) (y - x) - inner ℝ (gradientWithin f Q x) (y - x) := by
    simpa [inner_sub_left] using hinner_mono
  linarith

end ConvexOn

/-- A real-valued function `f` differentiable within a convex set `Q` is convex on `Q`
if and only if its within-set gradient is monotone on `Q`. -/
-- Proof sketch: combine the internal forward and reverse implications between convexity and the
-- monotonicity inequality for `gradientWithin f Q`.
theorem convexOn_iff_gradientWithinMonotoneOn
    (hQ : Convex ℝ Q)
    (hf_diff : DifferentiableOn ℝ f Q) :
    ConvexOn ℝ Q f ↔ GradientWithinMonotoneOn Q f :=
  ⟨fun hf_conv ↦ ConvexOn.gradient_monotone hf_conv hf_diff,
    ConvexOn.of_gradientWithin_monotone hQ hf_diff⟩

end

namespace UniformConvexOn

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Q : Set E} {d : E → ℝ} {σp p : ℝ}

/-- A power lower bound with nonnegative coefficient implies monotonicity of the within-set
gradient. -/
private theorem gradient_monotone_of_power_lower_bound_nonneg
    (hσp : 0 ≤ σp)
    (hmono :
      ∀ ⦃x y : E⦄, x ∈ Q → y ∈ Q →
        σp * Real.rpow ‖x - y‖ p ≤ inner ℝ (gradientWithin d Q x - gradientWithin d Q y) (x - y)) :
    GradientWithinMonotoneOn Q d := by
  intro x y hx hy
  -- The power lower bound is nonnegative.
  have hpair := hmono hx hy
  have hpow_nonneg : 0 ≤ σp * Real.rpow ‖x - y‖ p := by
    exact mul_nonneg hσp (Real.rpow_nonneg (norm_nonneg (x - y)) _)
  exact le_trans hpow_nonneg hpair

/-- A function differentiable within a convex set is convex there if its within-set gradient
satisfies a power lower bound with nonnegative coefficient. -/
private theorem convexOn_of_power_gradient_monotone_nonneg
    (hσp : 0 ≤ σp)
    (hQ : Convex ℝ Q)
    (hd : DifferentiableOn ℝ d Q)
    (hmono :
      ∀ ⦃x y : E⦄, x ∈ Q → y ∈ Q →
        σp * Real.rpow ‖x - y‖ p ≤ inner ℝ (gradientWithin d Q x - gradientWithin d Q y) (x - y)) :
    ConvexOn ℝ Q d := by
  refine ConvexOn.of_gradientWithin_monotone hQ hd ?_
  exact gradient_monotone_of_power_lower_bound_nonneg (hσp := hσp) hmono

/-- A function `d` differentiable within a convex set `Q` is uniformly convex with modulus
`r ↦ (1 / p) * σp * r^p` if `p ≥ 2` and each within-set gradient difference paired with
the corresponding displacement is bounded below by `σp * ‖x - y‖^p` for points in `Q`. -/
-- Proof sketch: move along two synchronized segments from the weighted point to the endpoints.
-- The gradient pairing bounds the derivative of the weighted objective along those segments.
-- Subtract the corresponding power term and compare the corrected objective at zero and one.
theorem of_gradientWithin_power_monotone
    (hp : 2 ≤ p)
    (hQ : Convex ℝ Q)
    (hd : DifferentiableOn ℝ d Q)
    (hmono :
      ∀ ⦃x y : E⦄, x ∈ Q → y ∈ Q →
        σp * Real.rpow ‖x - y‖ p ≤ inner ℝ (gradientWithin d Q x - gradientWithin d Q y) (x - y)) :
    UniformConvexOn Q (uniformConvexPowerModulus σp p) d := by
  have hp_one : 1 ≤ p := by linarith
  have hp_ne : p ≠ 0 := by linarith
  refine ⟨hQ, ?_⟩
  intro x hx y hy a b ha hb hab
  let z : E := a • x + b • y
  let X : ℝ → E := AffineMap.lineMap z x
  let Y : ℝ → E := AffineMap.lineMap z y
  let c : ℝ := a * b * uniformConvexPowerModulus σp p ‖x - y‖
  let ψ : ℝ → ℝ := fun t ↦ a * d (X t) + b * d (Y t) - c * Real.rpow t p
  let ψ' : ℝ → ℝ := fun t ↦
    a * b * inner ℝ (gradientWithin d Q (X t) - gradientWithin d Q (Y t)) (x - y) -
      c * (p * Real.rpow t (p - 1))
  have hz : z ∈ Q := hQ hx hy ha hb hab
  have hX : Set.MapsTo X (Set.Icc (0 : ℝ) 1) Q :=
    fun _ ht ↦ hQ.lineMap_mem hz hx ht
  have hY : Set.MapsTo Y (Set.Icc (0 : ℝ) 1) Q :=
    fun _ ht ↦ hQ.lineMap_mem hz hy ht
  have hxz : x - z = b • (x - y) := by
    calc
      x - z = (a + b) • x - z := by rw [hab, one_smul]
      _ = b • (x - y) := by
        dsimp [z]
        rw [add_smul, smul_sub]
        abel
  have hyz : y - z = -(a • (x - y)) := by
    calc
      y - z = (a + b) • y - z := by rw [hab, one_smul]
      _ = -(a • (x - y)) := by
        dsimp [z]
        rw [add_smul, smul_sub]
        abel
  have hderiv (w : E) (hw : w ∈ Q) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s ↦ d (AffineMap.lineMap z w s))
        (inner ℝ (gradientWithin d Q (AffineMap.lineMap z w t)) (w - z)) (Set.Icc (0 : ℝ) 1) t := by
    have hmaps : Set.MapsTo (AffineMap.lineMap z w) (Set.Icc (0 : ℝ) 1) Q :=
      fun _ hs ↦ hQ.lineMap_mem hz hw hs
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hd _ (hmaps ht)).hasGradientWithinAt.hasFDerivWithinAt.comp_hasDerivWithinAt t
        AffineMap.hasDerivWithinAt_lineMap hmaps
  have hψ_deriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt ψ (ψ' t) (Set.Icc (0 : ℝ) 1) t := by
    have hrpow : HasDerivWithinAt (fun s : ℝ ↦ Real.rpow s p)
        (p * Real.rpow t (p - 1)) (Set.Icc (0 : ℝ) 1) t :=
      (Real.hasDerivAt_rpow_const (Or.inr hp_one)).hasDerivWithinAt
    have hdx := (hderiv x hx t ht).const_mul a
    have hdy := (hderiv y hy t ht).const_mul b
    have hweighted :
        a * inner ℝ (gradientWithin d Q (X t)) (x - z) + b * inner ℝ (gradientWithin d Q (Y t)) (y - z) =
          a * b * inner ℝ (gradientWithin d Q (X t) - gradientWithin d Q (Y t)) (x - y) := by
      rw [hxz, hyz, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
        inner_sub_left]
      ring
    dsimp [ψ, ψ']
    rw [← hweighted]
    exact (hdx.add hdy).sub (hrpow.const_mul c)
  have hψ_nonneg (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ ψ' t := by
    have hXY : X t - Y t = t • (x - y) := by
      simpa [X, Y, vsub_eq_sub, AffineMap.lineMap_apply_module] using
        AffineMap.lineMap_vsub_lineMap z x z y t
    have hpair := hmono (hX ⟨ht.1.le, ht.2.le⟩) (hY ⟨ht.1.le, ht.2.le⟩)
    have hpow_norm : Real.rpow (t * ‖x - y‖) p = Real.rpow t p * Real.rpow ‖x - y‖ p :=
      Real.mul_rpow ht.1.le (norm_nonneg (x - y))
    rw [hXY, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hpow_norm,
      real_inner_smul_right] at hpair
    have hrpow_t : Real.rpow t p = t * Real.rpow t (p - 1) := by
      calc
        Real.rpow t p = Real.rpow t (1 + (p - 1)) := by
          congr 1
          ring
        _ = t * Real.rpow t (p - 1) := by
          simpa only [Real.rpow_eq_pow, Real.rpow_one] using Real.rpow_add ht.1 1 (p - 1)
    rw [hrpow_t] at hpair
    have hscaled :
        t * (σp * Real.rpow ‖x - y‖ p * Real.rpow t (p - 1)) ≤
          t * inner ℝ (gradientWithin d Q (X t) - gradientWithin d Q (Y t)) (x - y) := by
      calc
        _ = σp * ((t * Real.rpow t (p - 1)) * Real.rpow ‖x - y‖ p) := by ring
        _ ≤ _ := hpair
    have hbound := le_of_mul_le_mul_left hscaled ht.1
    have hcoeff :
        c * (p * Real.rpow t (p - 1)) =
          a * b * (σp * Real.rpow ‖x - y‖ p * Real.rpow t (p - 1)) := by
      dsimp [c, uniformConvexPowerModulus]
      field_simp [hp_ne]
    change 0 ≤ a * b * inner ℝ (gradientWithin d Q (X t) - gradientWithin d Q (Y t)) (x - y) -
      c * (p * Real.rpow t (p - 1))
    rw [hcoeff]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hbound (mul_nonneg ha hb))
  have hψ_mono : MonotoneOn ψ (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := ψ')
      (convex_Icc (0 : ℝ) 1) (fun t ht ↦ (hψ_deriv t ht).continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun t ht ↦ (hψ_deriv t ⟨ht.1.le, ht.2.le⟩).mono Set.Ioo_subset_Icc_self
    · rw [interior_Icc]
      exact hψ_nonneg
  have hendpoint : ψ 0 ≤ ψ 1 := hψ_mono (by simp) (by simp) zero_le_one
  simpa [ψ, X, Y, c, z, hp_ne, ← add_mul, hab, smul_eq_mul] using hendpoint

end UniformConvexOn
