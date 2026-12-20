/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FirstOrder
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First-order convexity via within-set gradients -/

public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace ConvexOn

variable {Q : Set E} {f : E → ℝ}

/-- A convex function lies above every feasible tangent plane arising from an explicit within-set
gradient witness at the base point. -/
theorem lower_tangent_plane_of_hasGradientWithinAt
    (hf_conv : ConvexOn ℝ Q f)
    (x : E) (hx : x ∈ Q) (g : E) (hgrad : HasGradientWithinAt f g Q x) (y : E) (hy : y ∈ Q) :
    f y ≥ f x + inner ℝ g (y - x) := by
  simpa only [ge_iff_le, InnerProductSpace.toDual_apply_apply] using
    hf_conv.firstOrder_of_hasFDerivWithinAt hgrad.hasFDerivWithinAt hx hy

/-- A convex function differentiable within its domain at a feasible base point lies above the
tangent plane determined by the canonical within-set gradient there. -/
theorem lower_tangent_plane
    (hf_conv : ConvexOn ℝ Q f)
    (x : E) (hx : x ∈ Q) (hf_diff : DifferentiableWithinAt ℝ f Q x) (y : E) (hy : y ∈ Q) :
    f y ≥ f x + inner ℝ (gradientWithin f Q x) (y - x) :=
  lower_tangent_plane_of_hasGradientWithinAt hf_conv x hx (gradientWithin f Q x)
    hf_diff.hasGradientWithinAt y hy

/-- If `f` is convex on `X` and differentiable at `x ∈ X`, a point `y ∈ X` with
`f y < f x` gives a chord `y - x` with strictly negative pairing with the gradient at `x`. -/
theorem inner_sub_gradient_lt_zero_of_lt
    (f : E → ℝ) {x y : E} {X : Set E}
    (hx : x ∈ X) (hy : y ∈ X) (hf : ConvexOn ℝ X f)
    (hfdiff : DifferentiableAt ℝ f x) (hfyx : f y < f x) :
    inner ℝ (y - x) (gradient f x) < 0 := by
  have hsupport := hf.firstOrder_of_hasFDerivAt hfdiff.hasFDerivAt hx hy
  rw [← inner_gradient_left, real_inner_comm (y - x) (gradient f x)] at hsupport
  have hlt : f x + inner ℝ (y - x) (gradient f x) < f x + 0 := by
    simpa only [add_zero] using hsupport.trans_lt hfyx
  exact lt_of_add_lt_add_left hlt

end ConvexOn

/-- A function differentiable within a convex set is convex there exactly when it lies above
each tangent plane determined by its within-set gradient at a feasible point. -/
theorem convexOn_iff_lower_tangent_plane
    {Q : Set E} {f : E → ℝ}
    (hQ : Convex ℝ Q)
    (hf_diff : DifferentiableOn ℝ f Q) :
    ConvexOn ℝ Q f ↔
      ∀ ⦃x⦄, x ∈ Q → ∀ ⦃y⦄, y ∈ Q →
        f y ≥ f x + inner ℝ (gradientWithin f Q x) (y - x) := by
  constructor
  · intro hf_conv x hx y hy
    exact hf_conv.lower_tangent_plane x hx (hf_diff x hx) y hy
  · intro hlower
    refine convexOn_of_forall_linear_support
      (g := fun x ↦ (InnerProductSpace.toDual ℝ E (gradientWithin f Q x)).toLinearMap) hQ ?_
    intro x hx y hy
    change f x + InnerProductSpace.toDual ℝ E (gradientWithin f Q x) (y - x) ≤ f y
    rw [InnerProductSpace.toDual_apply_apply]
    exact hlower hx hy

/-- On a convex set, a `C¹` function is convex exactly when it lies above each tangent plane
determined by its within-set gradient. -/
theorem convexOn_iff_lower_tangent_plane_of_contDiffOn
    {Q : Set E} {f : E → ℝ}
    (hQ : Convex ℝ Q)
    (hf_C1 : ContDiffOn ℝ 1 f Q) :
    ConvexOn ℝ Q f ↔
      ∀ ⦃x⦄, x ∈ Q → ∀ ⦃y⦄, y ∈ Q →
        f y ≥ f x + inner ℝ (gradientWithin f Q x) (y - x) :=
  convexOn_iff_lower_tangent_plane hQ hf_C1.differentiableOn_one

section AmbientGradient

variable {S : Set E} {f : E → ℝ}

/-- On an open set, a differentiable convex function lies above each of its
first-order affine tangents. -/
theorem ConvexOn.gradient_support_of_differentiableOn
    (hS_open : IsOpen S) (hconv : ConvexOn ℝ S f) (hf : DifferentiableOn ℝ f S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    f y ≥ f x + inner ℝ (gradient f x) (y - x) := by
  have hfx := ((hf x hx).differentiableAt (hS_open.mem_nhds hx)).hasGradientAt
  simpa only [InnerProductSpace.toDual_apply_apply] using
    hconv.firstOrder_of_hasFDerivAt hfx.hasFDerivAt hx hy

/-- A real-valued function on a convex set is convex if its ambient gradient
gives an affine lower support at every point of the set. -/
theorem convexOn_of_gradient_support
    (hS_convex : Convex ℝ S)
    (hgrad : ∀ x ∈ S, ∀ y ∈ S, f y ≥ f x + inner ℝ (gradient f x) (y - x)) :
    ConvexOn ℝ S f := by
  refine convexOn_of_forall_linear_support
    (g := fun x ↦ (InnerProductSpace.toDual ℝ E (gradient f x)).toLinearMap) hS_convex ?_
  intro x hx y hy
  change f x + InnerProductSpace.toDual ℝ E (gradient f x) (y - x) ≤ f y
  rw [InnerProductSpace.toDual_apply_apply]
  exact hgrad x hx y hy

/-- A real-valued function differentiable on an open convex set is convex there
if and only if it lies above every affine tangent given by its ambient gradient. -/
theorem convexOn_iff_gradient_support
    (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hf : DifferentiableOn ℝ f S) :
    ConvexOn ℝ S f ↔
      ∀ x ∈ S, ∀ y ∈ S,
        f y ≥ f x + inner ℝ (gradient f x) (y - x) := by
  refine ⟨?_, convexOn_of_gradient_support hS_convex⟩
  intro hconv x hx y hy
  exact ConvexOn.gradient_support_of_differentiableOn hS_open hconv hf hx hy

/-- A strictly convex function lies strictly above its ambient gradient tangent at a
differentiable base point when evaluated at any distinct point of the convex set. -/
theorem StrictConvexOn.gradient_support_of_differentiableAt
    (hstrict : StrictConvexOn ℝ S f) {x y : E} (hfx : DifferentiableAt ℝ f x)
    (hx : x ∈ S) (hy : y ∈ S) (hyx : y ≠ x) :
    f y > f x + inner ℝ (gradient f x) (y - x) := by
  let z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hz : z ∈ S := hstrict.1 hx hy (by positivity) (by positivity) (by ring)
  have hmid : f z < (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y := by
    -- Strict convexity bounds the midpoint value by the average of the endpoint values.
    simpa [z, smul_eq_mul, add_comm, add_left_comm, add_assoc] using
      hstrict.2 hx hy hyx.symm (by positivity) (by positivity) (by ring)
  have hsupport : f z ≥ f x + inner ℝ (gradient f x) (z - x) := by
    simpa only [InnerProductSpace.toDual_apply_apply] using
      hstrict.convexOn.firstOrder_of_hasFDerivAt hfx.hasGradientAt.hasFDerivAt hx hz
  have hzsub : z - x = (1 / 2 : ℝ) • (y - x) := by
    have hzline : z = AffineMap.lineMap x y (1 / 2 : ℝ) := by
      dsimp [z]
      rw [AffineMap.lineMap_apply_module]
      norm_num
    calc
      z - x = AffineMap.lineMap x y (1 / 2 : ℝ) - x := by rw [hzline]
      _ = (1 / 2 : ℝ) • (y - x) := by
        simp [AffineMap.lineMap_apply_module', sub_eq_add_neg, add_comm]
  have hsupport' : f x + (1 / 2 : ℝ) * inner ℝ (gradient f x) (y - x) ≤ f z := by
    have hsupport'' : f x + inner ℝ (gradient f x) (z - x) ≤ f z := by linarith
    rw [hzsub, real_inner_smul_right] at hsupport''
    exact hsupport''
  linarith

/-- A function on a convex set is strictly convex if it lies strictly above each ambient
gradient tangent at every feasible point distinct from the base point. -/
theorem strictConvexOn_of_gradient_support
    (hS_convex : Convex ℝ S)
    (hgrad : ∀ x ∈ S, ∀ y ∈ S, y ≠ x →
      f y > f x + inner ℝ (gradient f x) (y - x)) :
    StrictConvexOn ℝ S f := by
  refine ⟨hS_convex, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let z := a • x + b • y
  have hz : z ∈ S := hS_convex hx hy ha.le hb.le hab
  have hzx : x ≠ z := by
    have hba : b = 1 - a := by linarith
    have hzline : z = AffineMap.lineMap y x a := by
      simp [z, AffineMap.lineMap_apply_module, hba, add_comm]
    intro hzx
    rw [hzline] at hzx
    rcases (AffineMap.lineMap_eq_right_iff (p₀ := y) (p₁ := x) (c := a)).1 hzx.symm with h' | h'
    · exact hxy h'.symm
    · linarith
  have hzy : y ≠ z := by
    have hab' : a = 1 - b := by linarith
    have hzline : z = AffineMap.lineMap x y b := by
      simp [z, AffineMap.lineMap_apply_module, hab', add_comm]
    intro hzy
    rw [hzline] at hzy
    rcases (AffineMap.lineMap_eq_right_iff (p₀ := x) (p₁ := y) (c := b)).1 hzy.symm with h' | h'
    · exact hxy h'
    · linarith
  have hx_support := hgrad z hz x hx hzx
  have hy_support := hgrad z hz y hy hzy
  have hx_mul : a * (f z + inner ℝ (gradient f z) (x - z)) < a * f x :=
    (mul_lt_mul_of_pos_left hx_support ha)
  have hy_mul : b * (f z + inner ℝ (gradient f z) (y - z)) < b * f y :=
    (mul_lt_mul_of_pos_left hy_support hb)
  have hcancel_vec : a • (x - z) + b • (y - z) = 0 := by
    -- The weighted displacements from the convex combination cancel.
    calc
      a • (x - z) + b • (y - z) = (a • x + b • y) - (a • z + b • z) := by
        rw [smul_sub, smul_sub]
        abel_nf
      _ = (a • x + b • y) - z := by
        rw [← add_smul, hab, one_smul]
      _ = z - z := by rfl
      _ = 0 := sub_self z
  have hcancel :
      a * inner ℝ (gradient f z) (x - z) + b * inner ℝ (gradient f z) (y - z) = 0 := by
    calc
      a * inner ℝ (gradient f z) (x - z) + b * inner ℝ (gradient f z) (y - z)
          = inner ℝ (gradient f z) (a • (x - z) + b • (y - z)) := by
              rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = inner ℝ (gradient f z) 0 := by rw [hcancel_vec]
      _ = 0 := by simp
  have hsum : a * (f z + inner ℝ (gradient f z) (x - z)) +
      b * (f z + inner ℝ (gradient f z) (y - z)) < a * f x + b * f y :=
    add_lt_add hx_mul hy_mul
  have hleft :
      a * (f z + inner ℝ (gradient f z) (x - z)) +
        b * (f z + inner ℝ (gradient f z) (y - z)) = f z := by
    calc
      a * (f z + inner ℝ (gradient f z) (x - z)) +
          b * (f z + inner ℝ (gradient f z) (y - z))
          = (a + b) * f z +
              (a * inner ℝ (gradient f z) (x - z) +
                b * inner ℝ (gradient f z) (y - z)) := by ring
      _ = f z + 0 := by rw [hab, one_mul, hcancel]
      _ = f z := by ring
  simpa [z, smul_eq_mul] using hleft ▸ hsum

/-- A real-valued function differentiable on an open convex set is strictly convex there
if and only if its value at each point is strictly above the affine tangent
from every distinct base point in the set. -/
theorem strictConvexOn_iff_gradient_support
    (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hf : DifferentiableOn ℝ f S) :
    StrictConvexOn ℝ S f ↔
      ∀ x ∈ S, ∀ y ∈ S, y ≠ x →
        f y > f x + inner ℝ (gradient f x) (y - x) := by
  refine ⟨?_, strictConvexOn_of_gradient_support hS_convex⟩
  intro hstrict x hx y hy hyx
  exact hstrict.gradient_support_of_differentiableAt
    ((hf x hx).differentiableAt (hS_open.mem_nhds hx)) hx hy hyx

end AmbientGradient
