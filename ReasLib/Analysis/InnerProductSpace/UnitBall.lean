/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiability of the radial map into the unit ball

The Fréchet derivative of x ↦ √(1 + ‖x‖²) is the inner-product functional
represented by x / √(1 + ‖x‖²). Along each affine line the radial map has a
derivative bounded by the norm of the line direction. This yields global
nonexpansiveness of the radial map and a 1-Lipschitz Fréchet derivative for
the square-root function.

On the real line the radial map has the everywhere positive derivative
1 / (√(1 + t²))³, and the square-root function is continuously differentiable
with 1-Lipschitz gradient.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 5.
-/

@[expose] public section

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Fréchet derivative of `x ↦ √(1 + ‖x‖²)` is the inner-product functional
associated to the canonical unit-ball map at `x`. -/
lemma hasFDerivAt_sqrtOneAddSqNorm (x : E) :
    HasFDerivAt
      (fun y : E ↦ Real.sqrt (1 + ‖y‖ ^ (2 : ℕ)))
      ((innerSL ℝ) (OpenPartialHomeomorph.univUnitBall x))
      x := by
  -- Differentiate the positive scalar profile `1 + ‖x‖²`.
  have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ (2 : ℕ)) (2 • innerSL ℝ x) x :=
    hasStrictFDerivAt_norm_sq x |>.hasFDerivAt
  have hbase : HasFDerivAt (fun y : E ↦ 1 + ‖y‖ ^ (2 : ℕ)) (2 • innerSL ℝ x) x := by
    convert! (hasFDerivAt_const (1 : ℝ) x).add hsq using 1
    ext y
    simp
  have hpos : (1 + ‖x‖ ^ (2 : ℕ) : ℝ) ≠ 0 := by
    positivity
  have hsqrt : Real.sqrt (1 + ‖x‖ ^ (2 : ℕ)) ≠ 0 := by
    positivity
  -- Then apply the scalar square-root chain rule and simplify the coefficient.
  convert! hbase.sqrt hpos using 1
  ext y
  field_simp [hsqrt]
  simp [OpenPartialHomeomorph.univUnitBall_apply, smul_apply, innerSL_apply_apply]
  ring_nf

/-- The Fréchet derivative field of `x ↦ √(1 + ‖x‖²)` is the `innerSL` image of
the canonical unit-ball map. -/
lemma fderiv_sqrtOneAddSqNorm_eq (x : E) :
    fderiv ℝ (fun y : E ↦ Real.sqrt (1 + ‖y‖ ^ (2 : ℕ))) x = (innerSL ℝ) (OpenPartialHomeomorph.univUnitBall x) := by
  -- Unbundle the explicit derivative witness from `hasFDerivAt_sqrtOneAddSqNorm`.
  simpa using (hasFDerivAt_sqrtOneAddSqNorm x).fderiv

/-- The inverse-square-root line coefficient equals the cubic-inverse radial coefficient. -/
private lemma radialLineInvCoeff_eq (z d : E) :
    -(inner ℝ (OpenPartialHomeomorph.univUnitBall z) d) / Real.sqrt (1 + ‖z‖ ^ (2 : ℕ)) ^ (2 : ℕ) =
      -(((Real.sqrt (1 + ‖z‖ ^ (2 : ℕ)) ^ (3 : ℕ))⁻¹ : ℝ) * inner ℝ z d) := by
  have hsqrt_ne : Real.sqrt (1 + ‖z‖ ^ (2 : ℕ)) ≠ 0 := by
    positivity
  -- Expand the radial map once and clear the denominator in a single spelling world.
  simp only [OpenPartialHomeomorph.univUnitBall_apply, real_inner_smul_left]
  field_simp [hsqrt_ne]

/-- Along an affine line, the inverse profile `1 / √(1 + ‖x‖²)` has a cubic-inverse derivative. -/
lemma hasDerivAt_invSqrtOneAddSqNormAlongLine (x d : E) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (Real.sqrt (1 + ‖x + s • d‖ ^ (2 : ℕ)))⁻¹)
      (-(((Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)) ^ (3 : ℕ))⁻¹ : ℝ) *
        inner ℝ (x + t • d) d))
      t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t :=
    by simpa [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
  have hsqrt :
      HasDerivAt
        (fun s : ℝ ↦ Real.sqrt (1 + ‖x + s • d‖ ^ (2 : ℕ)))
        ((innerSL ℝ (OpenPartialHomeomorph.univUnitBall (x + t • d))) d)
        t := by
    -- Compose the Fréchet derivative of `√(1 + ‖·‖²)` with the affine line.
    simpa [Function.comp] using!
      (hasFDerivAt_sqrtOneAddSqNorm (x := x + t • d)).comp_hasDerivAt t hline
  have hsqrt_ne : Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)) ≠ 0 := by
    positivity
  -- Normalize the inverse derivative before reusing it in the vector-valued product rule.
  simpa [radialLineInvCoeff_eq] using! hsqrt.inv hsqrt_ne

/-- Along an affine line, the derivative of the canonical unit-ball map is the tangential
term minus the radial correction term. -/
lemma OpenPartialHomeomorph.hasDerivAt_univUnitBallAlongLine (x d : E) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ OpenPartialHomeomorph.univUnitBall (x + s • d))
      (((Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)))⁻¹ : ℝ) • d -
        ((((Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)))⁻¹) ^ (3 : ℕ) : ℝ) *
          inner ℝ (x + t • d) d) • (x + t • d))
      t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t :=
    by simpa [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
  have hinv :
      HasDerivAt
        (fun s : ℝ ↦ (Real.sqrt (1 + ‖x + s • d‖ ^ (2 : ℕ)))⁻¹)
        (-(((Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)) ^ (3 : ℕ))⁻¹ : ℝ) *
          inner ℝ (x + t • d) d))
        t :=
    hasDerivAt_invSqrtOneAddSqNormAlongLine (x := x) (d := d) (t := t)
  -- Apply the product rule after normalizing the inverse derivative.
  convert! hinv.smul hline using 1
  rw [sub_eq_add_neg, neg_smul, inv_pow]

/-- The derivative of the canonical unit-ball map along an affine line has norm at most
the norm of the line direction. -/
lemma OpenPartialHomeomorph.norm_deriv_univUnitBallAlongLine_le (x d : E) (t : ℝ) :
    ‖(((Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)))⁻¹ : ℝ) • d -
        ((((Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)))⁻¹) ^ (3 : ℕ) : ℝ) *
          inner ℝ (x + t • d) d) • (x + t • d))‖ ≤ ‖d‖ := by
  let z : E := x + t • d
  let a : ℝ := (Real.sqrt (1 + ‖z‖ ^ (2 : ℕ)))⁻¹
  let v : E := a • d - ((a ^ (3 : ℕ) : ℝ) * inner ℝ z d) • z
  let c : ℝ := a ^ (3 : ℕ) * inner ℝ z d
  suffices hv_le : ‖v‖ ≤ ‖d‖ by
    simpa [z, a, v, c] using hv_le
  have hsq_unfactored :
      ‖v‖ ^ (2 : ℕ) =
        a ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) - 2 * (a * c * inner ℝ d z) +
          c ^ (2 : ℕ) * ‖z‖ ^ (2 : ℕ) := by
    -- Expand the squared norm of the explicit derivative vector.
    have ha_nonneg : 0 ≤ a := by
      positivity
    dsimp [v, c]
    rw [norm_sub_sq_real]
    simp [norm_smul, ha_nonneg, real_inner_smul_left, real_inner_smul_right, abs_of_nonneg]
    ring_nf
    rw [sq_abs]
  have hsq_expansion :
      ‖v‖ ^ (2 : ℕ) =
        a ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) -
          (a ^ (4 : ℕ) * (2 - a ^ (2 : ℕ) * ‖z‖ ^ (2 : ℕ))) * (inner ℝ z d) ^ (2 : ℕ) := by
    have hcomm : inner ℝ d z = inner ℝ z d := by
      simpa using (real_inner_comm z d)
    calc
      ‖v‖ ^ (2 : ℕ) = a ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) - 2 * (a * c * inner ℝ d z) +
          c ^ (2 : ℕ) * ‖z‖ ^ (2 : ℕ) := hsq_unfactored
      _ = a ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) -
          (a ^ (4 : ℕ) * (2 - a ^ (2 : ℕ) * ‖z‖ ^ (2 : ℕ))) * (inner ℝ z d) ^ (2 : ℕ) := by
            simp [c, hcomm]
            ring
  have hsqrt_ne : Real.sqrt (1 + ‖z‖ ^ (2 : ℕ)) ≠ 0 := by
    positivity
  have hscale_eq_one : a ^ (2 : ℕ) * (1 + ‖z‖ ^ (2 : ℕ)) = 1 := by
    -- Record the normalization identity `a² (1 + ‖z‖²) = 1`.
    dsimp [a]
    field_simp [hsqrt_ne]
    rw [sq, Real.sq_sqrt (by positivity)]
  have hradial_le_one : a ^ (2 : ℕ) * ‖z‖ ^ (2 : ℕ) ≤ 1 := by
    -- The normalized radial factor is bounded by `1`.
    have ha_nonneg : 0 ≤ a ^ (2 : ℕ) := by positivity
    have hnorm_nonneg : 0 ≤ ‖z‖ ^ (2 : ℕ) := by positivity
    nlinarith [hscale_eq_one]
  have ha_sq_le_one : a ^ (2 : ℕ) ≤ 1 := by
    -- The scalar coefficient itself has absolute value at most `1`.
    have ha_nonneg : 0 ≤ a ^ (2 : ℕ) := by positivity
    have hsum_nonneg : 0 ≤ ‖z‖ ^ (2 : ℕ) := by positivity
    nlinarith [hscale_eq_one]
  have hcorrection_nonneg : 0 ≤ a ^ (4 : ℕ) * (2 - a ^ (2 : ℕ) * ‖z‖ ^ (2 : ℕ)) := by
    -- The correction term has nonnegative coefficient, so subtracting it
    -- can only decrease the norm.
    have hfactor_nonneg : 0 ≤ 2 - a ^ (2 : ℕ) * ‖z‖ ^ (2 : ℕ) := by
      nlinarith [hradial_le_one]
    positivity
  have hsq_le_scaled : ‖v‖ ^ (2 : ℕ) ≤ a ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
    rw [hsq_expansion]
    nlinarith [sq_nonneg (inner ℝ z d), hcorrection_nonneg]
  have hsq_le : ‖v‖ ^ (2 : ℕ) ≤ ‖d‖ ^ (2 : ℕ) := by
    have hnorm_nonneg : 0 ≤ ‖d‖ ^ (2 : ℕ) := by positivity
    nlinarith [hsq_le_scaled, ha_sq_le_one]
  -- Compare nonnegative square roots to finish the norm estimate.
  nlinarith [hsq_le, norm_nonneg v, norm_nonneg d]

/-- The canonical map `x ↦ x / √(1 + ‖x‖²)` is nonexpansive on the whole space. -/
lemma OpenPartialHomeomorph.lipschitzOnWith_univUnitBall :
    LipschitzOnWith (1 : NNReal) (fun x : E ↦ OpenPartialHomeomorph.univUnitBall x) Set.univ := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x _ y _
  let φ : ℝ → E := fun t ↦ OpenPartialHomeomorph.univUnitBall (y + t • (x - y))
  let φ' : ℝ → E := fun t ↦
    (((Real.sqrt (1 + ‖y + t • (x - y)‖ ^ (2 : ℕ)))⁻¹ : ℝ) • (x - y) -
      ((((Real.sqrt (1 + ‖y + t • (x - y)‖ ^ (2 : ℕ)))⁻¹) ^ (3 : ℕ) : ℝ) *
        inner ℝ (y + t • (x - y)) (x - y)) • (y + t • (x - y)))
  have hdiff :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    -- Restrict the explicit line derivative to the segment `[0, 1]`.
    simpa [φ, φ'] using
      (OpenPartialHomeomorph.hasDerivAt_univUnitBallAlongLine (x := y) (d := x - y) (t := t)).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ ‖x - y‖ := by
    intro t ht
    -- The derivative bound is uniform along the segment.
    simpa [φ'] using OpenPartialHomeomorph.norm_deriv_univUnitBallAlongLine_le (x := y) (d := x - y) (t := t)
  -- Apply the one-dimensional mean-value estimate on the segment.
  simpa [φ, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' hdiff hbound

/-- On a real inner-product space, `x ↦ √(1 + ‖x‖²)` is differentiable everywhere
and its Fréchet derivative field is globally `1`-Lipschitz. -/
theorem sqrt_one_add_sq_norm_is_l_smooth_innerProductSpace :
    (∀ x ∈ (Set.univ : Set E),
      DifferentiableAt ℝ (fun y : E ↦ Real.sqrt (1 + ‖y‖ ^ (2 : ℕ))) x) ∧
      LipschitzOnWith (1 : NNReal)
        (fderiv ℝ (fun y : E ↦ Real.sqrt (1 + ‖y‖ ^ (2 : ℕ)))) Set.univ := by
  refine ⟨?_, ?_⟩
  · -- Differentiability follows from the explicit Fréchet derivative formula.
    intro x _
    exact (hasFDerivAt_sqrtOneAddSqNorm x).differentiableAt
  · -- The derivative field is the `innerSL` image of the radial map, so its Lipschitz estimate
    -- reduces to the nonexpansiveness of `OpenPartialHomeomorph.univUnitBall`.
    have hRadial := OpenPartialHomeomorph.lipschitzOnWith_univUnitBall (E := E)
    rw [lipschitzOnWith_iff_norm_sub_le] at hRadial ⊢
    intro x hx y hy
    calc
      ‖fderiv ℝ (fun z : E ↦ Real.sqrt (1 + ‖z‖ ^ (2 : ℕ))) x
          - fderiv ℝ (fun z : E ↦ Real.sqrt (1 + ‖z‖ ^ (2 : ℕ))) y‖
        = ‖(innerSL ℝ) (OpenPartialHomeomorph.univUnitBall x) - (innerSL ℝ) (OpenPartialHomeomorph.univUnitBall y)‖ := by
            simp [fderiv_sqrtOneAddSqNorm_eq]
      _ = ‖(innerSL ℝ) (OpenPartialHomeomorph.univUnitBall x - OpenPartialHomeomorph.univUnitBall y)‖ := by
            rw [← map_sub]
      _ = ‖OpenPartialHomeomorph.univUnitBall x - OpenPartialHomeomorph.univUnitBall y‖ := by
            simpa using
              (innerSL_apply_norm (𝕜 := ℝ) (E := E) (OpenPartialHomeomorph.univUnitBall x - OpenPartialHomeomorph.univUnitBall y))
      _ ≤ (1 : ℝ) * ‖x - y‖ := hRadial hx hy

end

namespace Real

/-- The scalar unit-ball map sends `t` to `t / √(1 + t²)`. -/
def divSqrtOneAddSq (t : ℝ) : ℝ :=
  t / Real.sqrt (1 + t ^ (2 : ℕ))

/-- The scalar unit-ball map agrees pointwise with the canonical real unit-ball homeomorphism. -/
theorem divSqrtOneAddSq_eq_univUnitBall (t : ℝ) :
    divSqrtOneAddSq t = OpenPartialHomeomorph.univUnitBall t := by
  rw [divSqrtOneAddSq, OpenPartialHomeomorph.univUnitBall_apply, norm_eq_abs, sq_abs,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The derivative of `t ↦ √(1 + t²)` at `x` is `x / √(1 + x²)`. -/
private theorem hasDerivAt_sqrtOneAddSq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ (2 : ℕ)))
      (x / Real.sqrt (1 + x ^ (2 : ℕ))) x := by
  -- Differentiate the inner quadratic, then apply the square-root chain rule.
  have h_inner : HasDerivAt (fun y : ℝ ↦ 1 + y ^ (2 : ℕ)) (2 * x) x := by
    simpa [pow_two, two_mul] using (((hasDerivAt_id' x).pow 2).const_add 1)
  have hx : (1 + x ^ (2 : ℕ)) ≠ 0 := by positivity
  have hs : Real.sqrt (1 + x ^ (2 : ℕ)) ≠ 0 := by positivity
  convert h_inner.sqrt hx using 1
  field_simp [hs]

/-- The quotient `t ↦ t / √(1 + t²)` has derivative `((√(1 + t²))⁻¹)^3`. -/
theorem hasDerivAt_divSqrtOneAddSq (x : ℝ) :
    HasDerivAt divSqrtOneAddSq
      ((Real.sqrt (1 + x ^ (2 : ℕ)))⁻¹ ^ (3 : ℕ)) x := by
  let s : ℝ := Real.sqrt (1 + x ^ (2 : ℕ))
  have hs : s ≠ 0 := by
    dsimp [s]
    positivity
  have hsq : s ^ (2 : ℕ) = 1 + x ^ (2 : ℕ) := Real.sq_sqrt (by positivity)
  have hdiv : HasDerivAt divSqrtOneAddSq ((s - x * (x / s)) / s ^ (2 : ℕ)) x := by
    change HasDerivAt (fun y : ℝ ↦ y / Real.sqrt (1 + y ^ (2 : ℕ)))
      ((s - x * (x / s)) / s ^ (2 : ℕ)) x
    simpa only [one_mul] using
      (hasDerivAt_id' x).fun_div (hasDerivAt_sqrtOneAddSq x) hs
  -- The quotient rule simplifies using the square of the positive denominator.
  have hcoeff : (s - x * (x / s)) / s ^ (2 : ℕ) = s⁻¹ ^ (3 : ℕ) := by
    calc
      _ = (s ^ (2 : ℕ) - x ^ (2 : ℕ)) / s ^ (3 : ℕ) := by
        field_simp [hs]
      _ = _ := by rw [hsq, add_sub_cancel_right, one_div, inv_pow]
  rw [hcoeff] at hdiv
  exact hdiv

/-- The derivative of `t ↦ t / √(1 + t²)` is `1 / (√(1 + t²))^3`. -/
theorem deriv_divSqrtOneAddSq (t : ℝ) :
    deriv divSqrtOneAddSq t = 1 / (Real.sqrt (1 + t ^ (2 : ℕ)) ^ (3 : ℕ)) := by
  simpa only [one_div, inv_pow] using (hasDerivAt_divSqrtOneAddSq t).deriv

/-- The derivative of `t ↦ t / √(1 + t²)` is nonzero at every real point. -/
theorem deriv_divSqrtOneAddSq_ne_zero (t : ℝ) :
    deriv divSqrtOneAddSq t ≠ 0 := by
  rw [deriv_divSqrtOneAddSq]
  positivity

open scoped Gradient

/-- The real function `x ↦ √(1 + x²)` is continuously differentiable, and its gradient
is globally `1`-Lipschitz. The radicand is everywhere positive, and the gradient
`x ↦ x / √(1 + x²)` has derivative `(√(1 + x²))⁻¹ ^ 3` with norm at most `1`. -/
theorem contDiffOne_lipschitzWith_gradient_sqrt_one_add_sq :
    ContDiff ℝ 1 (fun x : ℝ ↦ √(1 + x ^ 2)) ∧
      LipschitzWith 1 (∇ (fun x : ℝ ↦ √(1 + x ^ 2))) := by
  have hcontDiff : ContDiff ℝ 1 (fun x : ℝ ↦ √(1 + x ^ 2)) := by
    have hpoly : ContDiff ℝ 1 (fun x : ℝ ↦ 1 + x ^ 2) := by
      fun_prop
    exact hpoly.sqrt (fun x ↦ by positivity)
  have hgrad : ∇ (fun x : ℝ ↦ √(1 + x ^ 2)) = divSqrtOneAddSq := by
    funext x
    simpa only [gradient_eq_deriv', divSqrtOneAddSq] using (hasDerivAt_sqrtOneAddSq x).deriv
  refine ⟨hcontDiff, ?_⟩
  rw [hgrad]
  refine lipschitzWith_of_nnnorm_deriv_le (fun x ↦ (hasDerivAt_divSqrtOneAddSq x).differentiableAt) ?_
  intro x
  rw [(hasDerivAt_divSqrtOneAddSq x).deriv, nnnorm_pow, nnnorm_inv]
  have hsqrt : 1 ≤ √(1 + x ^ 2) := by
    rw [Real.one_le_sqrt]
    nlinarith [sq_nonneg x]
  have hs : (1 : NNReal) ≤ ‖√(1 + x ^ 2)‖₊ := by
    change (1 : ℝ) ≤ ‖√(1 + x ^ 2)‖
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hsqrt
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hs)

end Real
