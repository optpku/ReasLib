/-
Copyright (c) 2023 Chenyi Li, Ziyu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang
-/
module
public import ReasLib.Analysis.Convex.FirstOrder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Strong convexity through quadratic shifts and derivatives

The parameter is any real number. The derivative interfaces do not require
completeness, a gradient representative, or convexity of the unshifted function.
-/
public section
noncomputable section
open Set InnerProductSpace

section AddConvexOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Q : Set E} {f g : E → ℝ} {μ : ℝ}

/-- Adding a convex function to a strongly convex function preserves the latter's strong-convexity
modulus on the common domain. -/
lemma StrongConvexOn.add_convexOn
    (hg : StrongConvexOn Q μ g) (hf : ConvexOn ℝ Q f) :
    StrongConvexOn Q μ (f + g) := by
  simpa [StrongConvexOn] using hf.uniformConvexOn_zero.add hg

end AddConvexOn

/-- A real objective is smoothly strongly convex when it has a positive strong-convexity
modulus, is continuously differentiable, and has a globally Lipschitz derivative. -/
@[expose] def IsSmoothStronglyConvex {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) : Prop :=
  ∃ μ : ℝ, ∃ L : NNReal, 0 < μ ∧ StrongConvexOn Set.univ μ f ∧
    ContDiff ℝ 1 f ∧ LipschitzWith L (fderiv ℝ f)

/-- Smooth strong convexity exposes its modulus and derivative Lipschitz constant. -/
theorem isSmoothStronglyConvex_iff {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} :
    IsSmoothStronglyConvex f ↔
      ∃ μ : ℝ, ∃ L : NNReal, 0 < μ ∧ StrongConvexOn Set.univ μ f ∧
        ContDiff ℝ 1 f ∧ LipschitzWith L (fderiv ℝ f) := by
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Set E} {f : E → ℝ} {m : ℝ}

/-- A centered quadratic perturbation of a convex function is strongly convex,
with the same real parameter, on its original convex domain. -/
theorem ConvexOn.strongConvexOn_add_quadratic (hf : ConvexOn ℝ s f) (m : ℝ) (z : E) :
    StrongConvexOn s m (fun u ↦ f u + m / 2 * ‖u - z‖ ^ 2) := by
  apply strongConvexOn_iff_convex.mpr
  have h := (hf.sub (((m • innerSL ℝ z).toLinearMap).concaveOn hf.1)).add_const
    (m / 2 * ‖z‖ ^ 2)
  convert! h using 1
  ext u
  change f u + m / 2 * ‖u-z‖^2 - m / 2 * ‖u‖^2 =
    f u - (m • innerSL ℝ z) u + m / 2 * ‖z‖^2
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
    norm_sub_sq_real]
  rw [real_inner_comm u z]
  ring

private lemma hasFDerivAt_sub_quadratic {x : E} {fx' : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f fx' x) (m : ℝ) :
    HasFDerivAt (fun u ↦ f u - m / 2 * ‖u‖ ^ 2) (fx' - m • innerSL ℝ x) x := by
  convert! hf.sub ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (m / 2)) using 1
  ext v
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- Strong convexity is equivalent to strong monotonicity of a supplied derivative field. -/
theorem strongConvexOn_iff_monotone_fderiv {f' : E → E →L[ℝ] ℝ}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x) :
    StrongConvexOn s m f ↔ ∀ x ∈ s, ∀ y ∈ s,
      m * ‖x - y‖ ^ 2 ≤ (f' x - f' y) (x - y) := by
  rw [strongConvexOn_iff_convex,
    convexOn_iff_monotone_fderiv hs (fun x hx ↦ hasFDerivAt_sub_quadratic (hf x hx) m)]
  have he (x y : E) :
      ((f' x - m • innerSL ℝ x) - (f' y - m • innerSL ℝ y)) (x - y) =
        (f' x - f' y) (x - y) - m * ‖x - y‖ ^ 2 := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      innerSL_apply_apply]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    ring
  simp_rw [he, sub_nonneg]

/-- A derivative at a single point gives the strong first-order support inequality. -/
theorem StrongConvexOn.firstOrder_of_hasFDerivAt {x y : E} {fx' : E →L[ℝ] ℝ}
    (hsc : StrongConvexOn s m f) (hfx : HasFDerivAt f fx' x)
    (hx : x ∈ s) (hy : y ∈ s) :
    f x + fx' (y - x) + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have h := (strongConvexOn_iff_convex.mp hsc).firstOrder_of_hasFDerivAt
    (hasFDerivAt_sub_quadratic hfx m) hx hy
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply] at h
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real, real_inner_comm x y]
  nlinarith [h]

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A nonnegative weighted sum of two strongly convex functions on a common set is strongly
convex, with modulus given by the corresponding weighted sum of moduli. -/
theorem StrongConvexOn.nonneg_weighted_add
    {Q : Set F} {f₁ f₂ : F → ℝ} {μ₁ μ₂ α₁ α₂ : ℝ}
    (hf₁ : StrongConvexOn Q μ₁ f₁)
    (hf₂ : StrongConvexOn Q μ₂ f₂)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    StrongConvexOn Q (α₁ * μ₁ + α₂ * μ₂) (α₁ • f₁ + α₂ • f₂) := by
  refine ⟨hf₁.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h₁ := mul_le_mul_of_nonneg_left (hf₁.2 hx hy ha hb hab) hα₁
  have h₂ := mul_le_mul_of_nonneg_left (hf₂.2 hx hy ha hb hab) hα₂
  have h := add_le_add h₁ h₂
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  ring_nf at h ⊢
  exact h

end

namespace SmoothInterpolation

open Filter
open scoped Topology

/-- A global minimizer of a strongly convex function enjoys the full quadratic
error bound, including when the function itself is not differentiable. -/
theorem strong_minimum_bound {H : E → ℝ} {m : ℝ}
    (hH : StrongConvexOn univ m H) {s : E} (hs : ∀ t, H s ≤ H t) (t : E) :
    H s + m / 2 * ‖t - s‖ ^ 2 ≤ H t := by
  have hstep (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
      m / 2 * ‖t - s‖ ^ 2 ≤ H t - H s + a * (m / 2 * ‖t - s‖ ^ 2) := by
    have hc := hH.2 (mem_univ t) (mem_univ s) ha.le (by linarith : 0 ≤ 1-a)
      (by ring : a + (1-a) = 1)
    have hb := hs (a • t + (1-a) • s)
    simp only [smul_eq_mul] at hc
    nlinarith
  have he : ∀ᶠ a : ℝ in 𝓝[>] 0,
      m / 2 * ‖t - s‖ ^ 2 ≤ H t - H s + a * (m / 2 * ‖t - s‖ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with a ha ha1
    exact hstep a ha ha1
  have hb := ge_of_tendsto (Continuous.tendsto
    (by fun_prop : Continuous (fun a : ℝ ↦ H t - H s + a * (m / 2 * ‖t - s‖ ^ 2))) 0 |>.mono_left nhdsWithin_le_nhds :
    Tendsto (fun a : ℝ ↦ H t - H s + a * (m / 2 * ‖t - s‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (H t - H s + 0 * (m / 2 * ‖t - s‖ ^ 2)))) he
  linarith

end SmoothInterpolation
