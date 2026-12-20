/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Perspective
public import ReasLib.Analysis.Convex.WithTopFunction
public import ReasLib.Analysis.Convex.QuadraticOverLinear
public import ReasLib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
import all ReasLib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The perspective of the scalar square

The extension `PerspectiveSquare.extension` takes the value `y² / t`
at positive scale `t`, zero at the origin, and positive infinity elsewhere.
Its effective domain is the perspective cone, whose interior is the
positive-scale half-plane.

Writing `r = y / t`, the Euclidean gradient on that half-plane is
`(-r², 2r)`. Its image is the parabola `g₁ = -g₂² / 4`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

public section

noncomputable section

open WithTopConvexAnalysis
open scoped Gradient Topology WithTopConvexAnalysis

namespace PerspectiveSquare

/-- The perspective of the scalar square in coordinates `(τ, y)`, extended by `+∞`
off the perspective cone. It takes the value zero at the origin. -/
noncomputable abbrev extension : ℝ × ℝ → WithTop ℝ :=
  fenchelPrimalExtension (perspectiveCone ℝ : Set (ℝ × ℝ))
    (perspectiveTransform (fun y : ℝ ↦ y ^ (2 : ℕ)))

/-- The origin belongs to the effective domain of the perspective-square extension. -/
theorem zero_mem_dom : (0 : ℝ × ℝ) ∈ dom extension :=
  mem_dom_fenchelPrimalExtension_iff.mpr (mem_perspectiveCone_iff.mpr (Or.inr rfl))

/-- At a pair `(τ, y)` with `τ > 0`, the perspective-square extension has value `y² / τ`. -/
theorem apply_of_pos {z : ℝ × ℝ} (hz : 0 < z.1) :
    extension z = ((z.2 ^ (2 : ℕ) / z.1 : ℝ) : WithTop ℝ) := by
  rw [extension, fenchelPrimalExtension_apply_of_mem (mem_perspectiveCone_iff.mpr (Or.inl hz)),
    perspectiveTransform_apply_of_pos _ hz]
  congr 1
  simp only [smul_eq_mul]
  field_simp

/-- The finite-value domain of the perspective-square extension is the perspective cone. -/
theorem dom_extension : dom extension = (perspectiveCone ℝ : Set (ℝ × ℝ)) :=
  dom_fenchelPrimalExtension

/-- The interior of the effective domain of the perspective-square extension is the
positive-first-coordinate half-plane. The origin is a boundary point of the effective domain. -/
theorem interior_dom_extension : interior (dom extension) = {z : ℝ × ℝ | 0 < z.1} := by
  rw [dom_extension, interior_perspectiveCone]

/-- Embedding the perspective-square extension into `EReal` gives the quadratic-over-linear
function with numerator and denominator coordinates exchanged. -/
theorem withTopToEReal_extension (z : ℝ × ℝ) :
    withTopToEReal (extension z) = quadratic_over_linear (z.2, z.1) := by
  by_cases hz : 0 < z.1
  · rw [apply_of_pos hz, quadratic_over_linear_of_pos hz]
    rfl
  by_cases hzero : z = 0
  · subst z
    rw [extension, fenchelPrimalExtension_apply_of_mem (mem_perspectiveCone_iff.mpr (Or.inr rfl)),
      perspectiveTransform_zero]
    change (0 : EReal) = quadratic_over_linear (0, 0)
    exact quadratic_over_linear_zero_zero.symm
  have hnotmem : z ∉ perspectiveCone ℝ := fun h ↦
    (mem_perspectiveCone_iff.mp h).elim hz hzero
  have hswap : (z.2, z.1) ≠ ((0, 0) : ℝ × ℝ) := fun h ↦
    hzero (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  rw [extension, fenchelPrimalExtension_apply_of_not_mem hnotmem,
    quadratic_over_linear_of_nonpos_of_ne_origin (le_of_not_gt hz) hswap]
  rfl

/-- At `(τ, y)` with `τ > 0`, the Euclidean gradient of the real representative of the
perspective-square extension is `(-(y / τ)², 2 * (y / τ))`. -/
theorem gradient_eq_of_pos {z : ℝ × ℝ} (hz : 0 < z.1) :
    @gradient ℝ (ℝ × ℝ) _ (L2Prod.normedAddCommGroupToProd ℝ ℝ)
      (L2Prod.innerProductSpaceToProd ℝ ℝ) (L2Prod.completeSpaceToProd ℝ ℝ)
      (withTopRealPart extension) z =
        (-((z.2 / z.1) ^ (2 : ℕ)), (2 : ℝ) * (z.2 / z.1)) := by
  -- Local instance justification (defeq pin): the derivative is taken with the norm in the gradient statement.
  letI := L2Prod.normedAddCommGroupToProd ℝ ℝ
  -- Local instance justification (defeq pin): the Riesz map must use the inner product in the gradient statement.
  letI := L2Prod.innerProductSpaceToProd ℝ ℝ
  -- Local instance justification (defeq pin): the Riesz map uses completeness for the fixed product geometry.
  letI := L2Prod.completeSpaceToProd ℝ ℝ
  let gradVec : ℝ × ℝ :=
    (-(z.2 ^ (2 : ℕ)) * (z.1 ^ (2 : ℕ))⁻¹, ((2 : ℝ) * z.2) * z.1⁻¹)
  -- The positive half-plane is open, so near z the real representative is the rational branch.
  have hEventual : withTopRealPart extension =ᶠ[𝓝 z]
      (fun w : ℝ × ℝ ↦ w.2 ^ (2 : ℕ) * w.1⁻¹) := by
    have hopen : IsOpen {w : ℝ × ℝ | 0 < w.1} :=
      isOpen_lt continuous_const continuous_fst
    filter_upwards [hopen.mem_nhds hz] with w hw
    change 0 < w.1 at hw
    simp only [withTopRealPart, Function.comp_apply, apply_of_pos hw, WithTop.untop₀_coe,
      div_eq_mul_inv]
  let fst : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) fst z := fst.hasFDerivAt
  have hsnd : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2) snd z := snd.hasFDerivAt
  have hsq : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 ^ (2 : ℕ)) (((2 : ℝ) * z.2) • snd) z := by
    simpa using hsnd.pow 2
  have hinv : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1⁻¹)
      ((-((z.1 ^ (2 : ℕ))⁻¹)) • fst) z := by
    exact (hasDerivAt_inv hz.ne').comp_hasFDerivAt z hfst
  have hmul : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 ^ (2 : ℕ) * w.1⁻¹)
      (z.2 ^ (2 : ℕ) • (-((z.1 ^ (2 : ℕ))⁻¹)) • fst +
        z.1⁻¹ • (((2 : ℝ) * z.2) • snd)) z :=
    hsq.mul hinv
  -- The product-rule derivative is the Riesz functional of the proposed gradient.
  have hdual : (InnerProductSpace.toDual ℝ (ℝ × ℝ) gradVec : (ℝ × ℝ) →L[ℝ] ℝ) =
      z.2 ^ (2 : ℕ) • (-((z.1 ^ (2 : ℕ))⁻¹)) • fst +
        z.1⁻¹ • (((2 : ℝ) * z.2) • snd) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [InnerProductSpace.toDual_apply_apply]
    change inner ℝ (WithLp.toLp 2 gradVec) (WithLp.toLp 2 w) = _
    rw [WithLp.prod_inner_apply]
    simp [fst, snd, gradVec]
    ring
  have hgrad : HasGradientAt (fun w : ℝ × ℝ ↦ w.2 ^ (2 : ℕ) * w.1⁻¹) gradVec z := by
    rw [hasGradientAt_iff_hasFDerivAt, hdual]
    exact hmul
  calc
    ∇ (withTopRealPart extension) z = gradVec := (hgrad.congr_of_eventuallyEq hEventual).gradient
    _ = (-((z.2 / z.1) ^ (2 : ℕ)), (2 : ℝ) * (z.2 / z.1)) := by
      apply Prod.ext <;> simp [gradVec, pow_two, div_eq_mul_inv] <;> ring

/-- The Euclidean gradient of the real representative of the perspective-square extension,
taken over the positive-first-coordinate half-plane, has image the parabola
`g₁ = -g₂² / 4`. -/
theorem gradient_image_eq_parabola :
    (fun z : ℝ × ℝ ↦
      @gradient ℝ (ℝ × ℝ) _ (L2Prod.normedAddCommGroupToProd ℝ ℝ)
        (L2Prod.innerProductSpaceToProd ℝ ℝ) (L2Prod.completeSpaceToProd ℝ ℝ)
        (withTopRealPart extension) z) '' {z : ℝ × ℝ | 0 < z.1} =
      {g : ℝ × ℝ | g.1 = -(g.2 ^ (2 : ℕ)) / 4} := by
  ext g
  constructor
  · rintro ⟨z, hz, rfl⟩
    -- Each gradient is parametrized by the slope z.2 / z.1.
    simp only [Set.mem_ofPred_eq, gradient_eq_of_pos hz]
    ring
  · intro hg
    -- The unit first coordinate realizes slope g.2 / 2.
    have hz : 0 < ((1, g.2 / 2) : ℝ × ℝ).1 := by norm_num
    refine ⟨(1, g.2 / 2), hz, ?_⟩
    dsimp only
    rw [gradient_eq_of_pos hz]
    apply Prod.ext
    · calc
        -((((g.2 / 2) / 1) ^ (2 : ℕ))) = -(g.2 ^ (2 : ℕ)) / 4 := by ring
        _ = g.1 := hg.symm
    · ring

end PerspectiveSquare
