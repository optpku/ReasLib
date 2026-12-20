/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LSmooth
public import ReasLib.Analysis.Convex.Conjugate.PositiveSqrtNorm
public import ReasLib.Analysis.InnerProductSpace.UnitBall
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import ReasLib.Data.Real.Positive
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Smooth approximations of convex functions

A smooth approximation at scale `μ > 0` is a convex lower approximation with
uniform error at most `β μ` and derivative Lipschitz constant `α / μ`.
Smoothability requires such an approximation at every positive scale and implies
convexity. The calculus covers nonnegative weighted sums and precomposition by
continuous affine maps.

On a proper real inner-product space, the radial function
`x ↦ √(‖x‖² + μ²) - μ` smooths the norm with error at most `μ` and derivative
Lipschitz constant `1 / μ`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

section

open PosReal

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `hμ` is a `1 / μ`-smooth approximation of `h` with nonnegative parameters
`(α, β)` when it is convex, satisfies `hμ ≤ h ≤ hμ + β μ`, and is globally
`(α / μ)`-smooth. -/
structure IsSmoothApproximationNonneg (h hμ : E → ℝ) (α β : NNReal) (μ : PosReal) : Prop where
  convex : ConvexOn ℝ Set.univ hμ
  lower_le (x : E) : hμ x ≤ h x
  upper_le (x : E) : h x ≤ hμ x + (β : ℝ) * (μ : ℝ)
  smooth : is_l_smooth_on hμ Set.univ (α / toNNReal μ)

/-- A function `hμ` is a `1 / μ`-smooth approximation of `h` with positive parameters `(α, β)`.
This is the positive-parameter specialization of `IsSmoothApproximationNonneg`, obtained by
coercing the parameters to `NNReal`. -/
abbrev IsSmoothApproximation (h hμ : E → ℝ) (α β μ : PosReal) : Prop :=
  IsSmoothApproximationNonneg h hμ (toNNReal α) (toNNReal β) μ

namespace IsSmoothApproximation

-- Proof sketch: copy the four fields of `hh`; the lower and upper comparison inequalities are
-- unchanged, and the positive parameters are viewed as nonnegative via `PosReal.toNNReal`.
/-- A positive-parameter smooth approximation is also a nonnegative-parameter smooth approximation
after coercing the parameters to `NNReal`. -/
theorem toNonneg
    {h hμ : E → ℝ} {α β μ : PosReal} (hh : IsSmoothApproximation h hμ α β μ) :
    IsSmoothApproximationNonneg h hμ (toNNReal α) (toNNReal β) μ :=
  hh

end IsSmoothApproximation

/-- A function `h : E → ℝ` is nonnegatively `(α, β)`-smoothable if for every `μ > 0` there exists
a `1 / μ`-smooth approximation of `h` with nonnegative parameters `(α, β)`. -/
def is_smoothable_nonneg (h : E → ℝ) (α β : NNReal) : Prop :=
  ∀ μ : PosReal, ∃ hμ : E → ℝ, IsSmoothApproximationNonneg h hμ α β μ

/-- A function `h : E → ℝ` is `(α, β)`-smoothable if for every `μ > 0` there exists a
`1 / μ`-smooth approximation of `h` with positive parameters `(α, β)`. This is the
positive-parameter specialization of `is_smoothable_nonneg`. -/
abbrev is_smoothable (h : E → ℝ) (α β : PosReal) : Prop :=
  is_smoothable_nonneg h (toNNReal α) (toNNReal β)

-- Proof sketch: for each `ε > 0`, choose the smoothing parameter `μ = ε / (β + 1)`. The
-- approximation inequalities and convexity of `hμ` yield the Jensen inequality for `h` up to the
-- additive error `β μ < ε`; then remove `ε` via `le_of_forall_pos_le_add`.
/-- A nonnegatively smoothable function is convex on the whole ambient space. -/
theorem is_smoothable_nonneg_convex
    {h : E → ℝ} {α β : NNReal} (hh : is_smoothable_nonneg h α β) :
    ConvexOn ℝ Set.univ h := by
  rw [ConvexOn]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  apply le_of_forall_pos_le_add
  intro ε hε
  let μ : PosReal := ⟨ε / ((β : ℝ) + 1), by
    refine div_pos hε ?_
    have hβ_nonneg : 0 ≤ (β : ℝ) := β.2
    linarith⟩
  rcases hh μ with ⟨hμ, hhμ⟩
  have hconv :
      hμ (a • x + b • y) ≤ a * hμ x + b * hμ y := by
    simpa [smul_eq_mul] using hhμ.convex.2 (by simp) (by simp) ha hb hab
  have hβμ_lt_ε : (β : ℝ) * (μ : ℝ) < ε := by
    have hβ_nonneg : 0 ≤ (β : ℝ) := β.2
    have hμ_pos : 0 < (μ : ℝ) := PosReal.coe_pos μ
    have hden_pos : 0 < (β : ℝ) + 1 := by
      linarith
    have hsum : ((β : ℝ) + 1) * (μ : ℝ) = ε := by
      change ((β : ℝ) + 1) * (ε / ((β : ℝ) + 1)) = ε
      field_simp [hden_pos.ne']
    nlinarith
  calc
    h (a • x + b • y) ≤ hμ (a • x + b • y) + (β : ℝ) * (μ : ℝ) := hhμ.upper_le _
    _ ≤ (a * hμ x + b * hμ y) + (β : ℝ) * (μ : ℝ) := by linarith
    _ ≤ (a * h x + b * h y) + (β : ℝ) * (μ : ℝ) := by
      gcongr
      · exact hhμ.lower_le x
      · exact hhμ.lower_le y
    _ ≤ (a * h x + b * h y) + ε := by linarith
    _ = a • h x + b • h y + ε := by simp [smul_eq_mul]

/-- A smoothable function is convex on the whole ambient space. -/
theorem is_smoothable_convex
    {h : E → ℝ} {α β : PosReal} (hh : is_smoothable h α β) :
    ConvexOn ℝ Set.univ h :=
  is_smoothable_nonneg_convex hh

-- Proof sketch: unfold `is_smoothable`; its defining clause already gives the required
-- approximation for the chosen positive parameter `μ`.
/-- For every positive parameter `μ`, a nonnegatively smoothable function admits a
`1 / μ`-smooth approximation with the same parameters `(α, β)`. -/
theorem is_smoothable_nonneg_exists_smooth_approximation
    {h : E → ℝ} {α β : NNReal} (hh : is_smoothable_nonneg h α β) (μ : PosReal) :
    ∃ hμ : E → ℝ, IsSmoothApproximationNonneg h hμ α β μ :=
  hh μ

/-- For every positive parameter `μ`, a smoothable function admits a `1 / μ`-smooth approximation
with the same parameters `(α, β)`. -/
theorem is_smoothable_exists_smooth_approximation
    {h : E → ℝ} {α β : PosReal} (hh : is_smoothable h α β) (μ : PosReal) :
    ∃ hμ : E → ℝ, IsSmoothApproximation h hμ α β μ :=
  hh μ

/-- A positively parametrized smoothable function is also nonnegatively smoothable after coercing
its parameters to `NNReal`. -/
theorem is_smoothable_to_nonneg
    {h : E → ℝ} {α β : PosReal} (hh : is_smoothable h α β) :
    is_smoothable_nonneg h (toNNReal α) (toNNReal β) :=
  hh

namespace IsSmoothApproximationNonneg

-- Combine convexity and pointwise approximation inequalities termwise; the sum rule and
-- weighted derivative-Lipschitz estimates give smoothness.
/-- A nonnegative linear combination of two `1 / μ`-smooth approximations is a
`1 / μ`-smooth approximation of the corresponding combination, with both parameters
obtained by the same linear combination. -/
theorem nonneg_weighted_sum
    {h1 h1μ h2 h2μ : E → ℝ} {α1 β1 α2 β2 : NNReal} {μ : PosReal}
    (hh1 : IsSmoothApproximationNonneg h1 h1μ α1 β1 μ)
    (hh2 : IsSmoothApproximationNonneg h2 h2μ α2 β2 μ)
    (gamma1 gamma2 : NNReal) :
    IsSmoothApproximationNonneg
      (fun x ↦ (gamma1 : ℝ) * h1 x + (gamma2 : ℝ) * h2 x)
      (fun x ↦ (gamma1 : ℝ) * h1μ x + (gamma2 : ℝ) * h2μ x)
      (gamma1 * α1 + gamma2 * α2)
      (gamma1 * β1 + gamma2 * β2)
      μ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Convexity is preserved by nonnegative scaling and addition.
    simpa [smul_eq_mul] using! (hh1.convex.smul gamma1.2).add (hh2.convex.smul gamma2.2)
  · intro x
    -- The lower approximation bounds combine termwise.
    gcongr
    · exact hh1.lower_le x
    · exact hh2.lower_le x
  · intro x
    -- The upper approximation bounds combine termwise, and the error coefficients add.
    have h1upper : (gamma1 : ℝ) * h1 x ≤ (gamma1 : ℝ) * (h1μ x + (β1 : ℝ) * (μ : ℝ)) :=
      mul_le_mul_of_nonneg_left (hh1.upper_le x) gamma1.2
    have h2upper : (gamma2 : ℝ) * h2 x ≤ (gamma2 : ℝ) * (h2μ x + (β2 : ℝ) * (μ : ℝ)) :=
      mul_le_mul_of_nonneg_left (hh2.upper_le x) gamma2.2
    calc
      (gamma1 : ℝ) * h1 x + (gamma2 : ℝ) * h2 x
          ≤ (gamma1 : ℝ) * (h1μ x + (β1 : ℝ) * (μ : ℝ)) +
              (gamma2 : ℝ) * (h2μ x + (β2 : ℝ) * (μ : ℝ)) := add_le_add h1upper h2upper
      _ =
          (gamma1 : ℝ) * h1μ x + (gamma2 : ℝ) * h2μ x +
            (((gamma1 * β1 + gamma2 * β2 : NNReal) : ℝ) * (μ : ℝ)) := by
            rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul]
            ring
  · -- Smoothness is exactly the weighted-sum smoothness theorem applied to the two models.
    simpa [div_eq_mul_inv, add_mul, mul_add, mul_assoc, mul_left_comm, mul_comm] using
      is_l_smooth_on.nonneg_weighted_sum
        (gamma1 := gamma1)
        (gamma2 := gamma2)
        hh1.smooth
        hh2.smooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Precomposing a `1 / μ`-smooth approximation with a continuous affine map multiplies
its smoothness parameter by the squared operator norm of the linear part and leaves the
error parameter unchanged. -/
theorem precompose_continuousAffineMap
    {h hμ : V → ℝ} {α β : NNReal} {μ : PosReal}
    (hh : IsSmoothApproximationNonneg h hμ α β μ)
    (φ : E →ᴬ[ℝ] V) :
    IsSmoothApproximationNonneg
      (fun x ↦ h (φ x))
      (fun x ↦ hμ (φ x))
      (α * ‖φ.contLinear‖₊ ^ (2 : ℕ))
      β
      μ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Convexity is preserved under affine precomposition.
    simpa [Function.comp] using! hh.convex.comp_affineMap (φ : E →ᵃ[ℝ] V)
  · intro x
    -- The lower approximation bound is evaluated at `φ x`.
    simpa using hh.lower_le (φ x)
  · intro x
    -- The upper approximation bound is evaluated at `φ x`.
    simpa using hh.upper_le (φ x)
  · -- The chain rule and two operator-norm estimates yield the new smoothness constant.
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      is_l_smooth_on.precompose_continuousAffineMap
        (φ := φ)
        (L := α / PosReal.toNNReal μ)
        hh.smooth

-- The continuous affine map `A.toContinuousAffineMap + ContinuousAffineMap.const ℝ E b`
-- has linear part `A` and value `A x + b` at `x`.
/-- Precomposing a `1 / μ`-smooth approximation by `x ↦ A x + b` multiplies its smoothness
parameter by `‖A‖²` and preserves its error parameter. -/
theorem precompose_linearMap_add
    {h hμ : V → ℝ} {α β : NNReal} {μ : PosReal}
    (hh : IsSmoothApproximationNonneg h hμ α β μ)
    (A : E →L[ℝ] V) (b : V) :
    IsSmoothApproximationNonneg
      (fun x ↦ h (A x + b))
      (fun x ↦ hμ (A x + b))
      (α * ‖A‖₊ ^ (2 : ℕ))
      β
      μ := by
  simpa [ContinuousAffineMap.add_contLinear] using
    hh.precompose_continuousAffineMap
      (A.toContinuousAffineMap + ContinuousAffineMap.const ℝ E b)

end IsSmoothApproximationNonneg

end

universe v

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace is_smoothable_nonneg

/-- Nonnegative smoothability is closed under nonnegative weighted sums, with both parameters
obtained by the same weighted sum. -/
theorem nonneg_weighted_sum
    {h1 h2 : E → ℝ} {α1 β1 α2 β2 : NNReal}
    (hh1 : is_smoothable_nonneg h1 α1 β1)
    (hh2 : is_smoothable_nonneg h2 α2 β2)
    (gamma1 gamma2 : NNReal) :
    is_smoothable_nonneg
      (fun x ↦ (gamma1 : ℝ) * h1 x + (gamma2 : ℝ) * h2 x)
      (gamma1 * α1 + gamma2 * α2)
      (gamma1 * β1 + gamma2 * β2) := by
  intro μ
  rcases hh1 μ with ⟨h1μ, hh1μ⟩
  rcases hh2 μ with ⟨h2μ, hh2μ⟩
  exact ⟨_, hh1μ.nonneg_weighted_sum hh2μ gamma1 gamma2⟩

/-- Precomposing a nonnegative smoothability witness by a continuous affine map multiplies the
smoothness parameter by `‖φ.contLinear‖²` and preserves the error parameter. -/
theorem precompose_continuousAffineMap
    {h : V → ℝ} {α β : NNReal}
    (hh : is_smoothable_nonneg h α β)
    (φ : E →ᴬ[ℝ] V) :
    is_smoothable_nonneg
      (fun x ↦ h (φ x))
      (α * ‖φ.contLinear‖₊ ^ (2 : ℕ))
      β := by
  intro μ
  rcases hh μ with ⟨hμ, hhμ⟩
  exact ⟨_, hhμ.precompose_continuousAffineMap φ⟩

end is_smoothable_nonneg

-- Proof sketch: first convert both smoothable inputs to `is_smoothable_nonneg`. For each `μ`,
-- choose the corresponding approximation witnesses and combine their convexity, pointwise bounds,
-- and smoothness estimates termwise. This is exactly the smooth-approximation closure mechanism
-- from `IsSmoothApproximationNonneg.nonneg_weighted_sum` lifted from one fixed `μ` to the
-- `∀ μ` smoothability predicate.
/-- A nonnegative linear combination of two positively parametrized smoothable functions is
nonnegatively smoothable, with both parameters obtained by the same linear combination. -/
theorem weighted_sum_is_smoothable_nonneg
    {h1 h2 : E → ℝ} {alpha1 beta1 alpha2 beta2 : PosReal}
    (gamma1 gamma2 : NNReal)
    (hh1 : is_smoothable h1 alpha1 beta1)
    (hh2 : is_smoothable h2 alpha2 beta2) :
    is_smoothable_nonneg
      (fun x ↦ (gamma1 : ℝ) * h1 x + (gamma2 : ℝ) * h2 x)
      (gamma1 * PosReal.toNNReal alpha1 + gamma2 * PosReal.toNNReal alpha2)
      (gamma1 * PosReal.toNNReal beta1 + gamma2 * PosReal.toNNReal beta2) := by
  simpa using
    is_smoothable_nonneg.nonneg_weighted_sum
      (is_smoothable_to_nonneg hh1)
      (is_smoothable_to_nonneg hh2)
      gamma1
      gamma2

-- Proof sketch: convert the smoothability of `h` to the nonnegative owner, then for each `μ`
-- precompose the chosen approximation with the continuous affine map
-- `A.toContinuousAffineMap + ContinuousAffineMap.const ℝ E b`; the approximation inequalities are
-- evaluated at `A x + b`, and the smoothness constant picks up the factor `‖A‖^2`. This is the
-- fixed-`μ` closure statement from
-- `IsSmoothApproximationNonneg.precompose_continuousAffineMap` lifted
-- to smoothability.
/-- If `h` is positively parametrized smoothable, then the affine precomposition
`x ↦ h (A x + b)` is nonnegatively smoothable with parameters `(α ‖A‖², β)`. -/
theorem affine_precomposition_is_smoothable_nonneg
    {h : V → ℝ} {alpha beta : PosReal}
    (A : E →L[ℝ] V) (b : V)
    (hh : is_smoothable h alpha beta) :
    is_smoothable_nonneg
      (fun x ↦ h (A x + b))
      (PosReal.toNNReal alpha * ‖A‖₊ ^ (2 : ℕ))
      (PosReal.toNNReal beta) := by
  simpa [ContinuousAffineMap.add_contLinear] using
    is_smoothable_nonneg.precompose_continuousAffineMap
      (is_smoothable_to_nonneg hh)
      (A.toContinuousAffineMap + ContinuousAffineMap.const ℝ E b)


end


section
variable {E : Type u} [NormedAddCommGroup E]
/-- The radial smoothing of the ambient norm with parameter `μ` is
`x ↦ √(‖x‖² + μ²) - μ`. On `EuclideanSpace ℝ (Fin n)` this is the textbook formula on `ℝ^n`. -/
def norm_smooth_approximation (μ : PosReal) : E → ℝ :=
  fun x ↦ (sqrt_alpha_sq_add_norm_sq_function μ x).toReal - μ

/-- Evaluating `norm_smooth_approximation μ` at `x` gives the radial smoothing formula
`√(‖x‖² + μ²) - μ`. -/
@[simp] theorem norm_smooth_approximation_apply (μ : PosReal) (x : E) :
    norm_smooth_approximation μ x =
      Real.sqrt (‖x‖ ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) - μ := by
  simp [norm_smooth_approximation, sqrt_alpha_sq_add_norm_sq_function, add_comm]

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

open scoped BigOperators

open WithLp

/- The proof follows the textbook route faithfully:
1. control the approximation error directly with elementary square-root inequalities;
2. prove convexity by combining convexity of the norm with convexity of the scalar radial profile
   `r ↦ √(r² + μ²)`;
3. rewrite the smoothing as a rescaled copy of Proposition 5.7 and transport smoothness through
   precomposition and scalar multiplication. -/


variable (μ : PosReal)

-- Proof sketch: rewrite the `WithLp 2` norm of a scalar pair using the standard
-- two-dimensional Euclidean norm formula.
/-- The `L²` norm of the scalar pair `(r, t)` is `√(r² + t²)`. -/
lemma euclidean_two_norm_eq_sqrt_add_sq
    (r t : ℝ) :
    ‖toLp 2 (r, t)‖ = Real.sqrt (r ^ (2 : ℕ) + t ^ (2 : ℕ)) := by
  -- The canonical `WithLp 2` pair norm is already the textbook square-root expression.
  simpa [Real.norm_eq_abs, sq_abs] using (WithLp.prod_norm_eq_of_L2 (toLp 2 (r, t)))

-- Proof sketch: rewrite the convex combination of the two lifted vectors `![r, μ]` and `![s, μ]`
-- as `![a r + b s, μ]`, then apply the triangle inequality in `ℝ²`.
/-- The scalar radial profile `r ↦ √(r² + μ²)` is convex on
`[0, ∞)`. -/
lemma sqrt_sq_add_parameter_convex
    {r s a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.sqrt ((a * r + b * s) ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) ≤
      a * Real.sqrt (r ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) +
        b * Real.sqrt (s ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) := by
  have hμ_nonneg : 0 ≤ (μ : ℝ) := le_of_lt (PosReal.coe_pos μ)
  let u := toLp 2 (r, (μ : ℝ))
  let v := toLp 2 (s, (μ : ℝ))
  have hu :
      ‖u‖ = Real.sqrt (r ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) := by
    -- The first lifted pair has the expected Euclidean norm.
    simpa [u] using euclidean_two_norm_eq_sqrt_add_sq r (μ : ℝ)
  have hv :
      ‖v‖ = Real.sqrt (s ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) := by
    -- The same identification holds at the second endpoint.
    simpa [v] using euclidean_two_norm_eq_sqrt_add_sq s (μ : ℝ)
  have hcomb :
      a • u + b • v = toLp 2 (a * r + b * s, (μ : ℝ)) := by
    -- The second coordinate collapses because `a + b = 1`.
    have hμcoord : a * (μ : ℝ) + b * (μ : ℝ) = (μ : ℝ) := by
      nlinarith
    calc
      a • u + b • v = a • toLp 2 (r, (μ : ℝ)) + b • toLp 2 (s, (μ : ℝ)) := by
        rfl
      _ = toLp 2 (a • (r, (μ : ℝ))) + toLp 2 (b • (s, (μ : ℝ))) := by
        rw [WithLp.toLp_smul, WithLp.toLp_smul]
      _ = toLp 2 (a • (r, (μ : ℝ)) + b • (s, (μ : ℝ))) := by
        rw [← WithLp.toLp_add]
      _ = toLp 2 (a * r + b * s, a * (μ : ℝ) + b * (μ : ℝ)) := by
        simp [Prod.smul_mk]
      _ = toLp 2 (a * r + b * s, (μ : ℝ)) := by
        rw [hμcoord]
  calc
    Real.sqrt ((a * r + b * s) ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ))
        = ‖toLp 2 (a * r + b * s, (μ : ℝ))‖ := by
            symm
            simpa using euclidean_two_norm_eq_sqrt_add_sq (a * r + b * s) (μ : ℝ)
    _ = ‖a • u + b • v‖ := by rw [hcomb]
    _ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
    _ = a * ‖u‖ + b * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * Real.sqrt (r ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) +
          b * Real.sqrt (s ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) := by
          rw [hu, hv]

-- Proof sketch: `x / μ = (1 / μ) • x`, so the inside of the square root is
-- `μ² * (1 + ‖x / μ‖²) = ‖x‖² + μ²`; positivity of `μ` lets us pull `μ` out of the square root.
/-- The smoothing can be rewritten as a rescaled copy of the unit radial profile
profile `x ↦ √(1 + ‖x‖²)`. -/
lemma norm_smooth_approximation_eq_rescaled_sqrt_one_add_sq_norm
    (x : E) :
    norm_smooth_approximation μ x =
      (μ : ℝ) * Real.sqrt (1 + ‖((1 / (μ : ℝ)) • x)‖ ^ (2 : ℕ)) - μ := by
  have hμ_pos : 0 < (μ : ℝ) := PosReal.coe_pos μ
  have hμ_nonneg : 0 ≤ (μ : ℝ) := le_of_lt hμ_pos
  have hμ_ne : (μ : ℝ) ≠ 0 := ne_of_gt hμ_pos
  have hnorm_div : ‖((1 / (μ : ℝ)) • x)‖ = ‖x‖ / (μ : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt (one_div_pos.mpr hμ_pos))]
    field_simp [hμ_ne]
  have hmul :
      ((μ : ℝ) ^ (2 : ℕ)) * (1 + ‖((1 / (μ : ℝ)) • x)‖ ^ (2 : ℕ)) =
        ‖x‖ ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ) := by
    rw [hnorm_div]
    field_simp [hμ_ne]
    ring
  calc
    norm_smooth_approximation μ x
        = Real.sqrt (‖x‖ ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) - μ := by
            rw [norm_smooth_approximation_apply]
    _ = Real.sqrt (((μ : ℝ) ^ (2 : ℕ)) * (1 + ‖((1 / (μ : ℝ)) • x)‖ ^ (2 : ℕ))) - μ := by
          rw [hmul]
    _ = Real.sqrt ((μ : ℝ) ^ (2 : ℕ)) *
          Real.sqrt (1 + ‖((1 / (μ : ℝ)) • x)‖ ^ (2 : ℕ)) - μ := by
          rw [Real.sqrt_mul (by positivity)]
    _ = (μ : ℝ) * Real.sqrt (1 + ‖((1 / (μ : ℝ)) • x)‖ ^ (2 : ℕ)) - μ := by
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hμ_nonneg]

-- Proof sketch: the lower inequality is `√(‖x‖² + μ²) ≤ ‖x‖ + μ`, and the upper inequality is
-- `‖x‖ ≤ √(‖x‖² + μ²)`; both are proved by squaring the nonnegative sides.
/-- The square-root smoothing lies between the norm and the norm shifted
up by `μ`. -/
lemma norm_smooth_approximation_bounds
    (x : E) :
    norm_smooth_approximation μ x ≤ ‖x‖ ∧
      ‖x‖ ≤ norm_smooth_approximation μ x + μ := by
  have hμ_pos : 0 < (μ : ℝ) := PosReal.coe_pos μ
  have hμ_nonneg : 0 ≤ (μ : ℝ) := le_of_lt hμ_pos
  have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
  constructor
  · -- The approximation is never above the original norm.
    rw [norm_smooth_approximation_apply]
    have hsqrt_le : Real.sqrt (‖x‖ ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) ≤ ‖x‖ + μ := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith
    linarith
  · -- Adding back the shift `μ` recovers an upper bound for the norm.
    rw [norm_smooth_approximation_apply]
    have hnorm_le :
        ‖x‖ ≤ Real.sqrt (‖x‖ ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) := by
      exact (Real.le_sqrt hnorm_nonneg (by positivity)).2 (by nlinarith)
    simpa using hnorm_le

-- Proof sketch: combine convexity of the norm with convexity of the scalar profile
-- `r ↦ √(r² + μ²)`, then subtract the constant `μ`.
/-- The square-root smoothing is convex on the whole space. -/
lemma norm_smooth_approximation_convexOn :
    ConvexOn ℝ Set.univ (norm_smooth_approximation (E := E) μ) := by
  rw [ConvexOn]
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hnorm :
      ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    -- The ambient norm is convex on the vector space.
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ha, abs_of_nonneg hb]
  have hmono :
      Real.sqrt (‖a • x + b • y‖ ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) ≤
        Real.sqrt ((a * ‖x‖ + b * ‖y‖) ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) := by
    -- Monotonicity of the square root reduces the claim to the norm convexity bound.
    apply Real.sqrt_le_sqrt
    nlinarith [hnorm, norm_nonneg (a • x + b • y)]
  have hscalar :
      Real.sqrt ((a * ‖x‖ + b * ‖y‖) ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) ≤
        a * Real.sqrt (‖x‖ ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) +
          b * Real.sqrt (‖y‖ ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) := by
    -- The remaining step is the scalar convexity of the radial profile.
    exact sqrt_sq_add_parameter_convex (μ := μ) ha hb hab
  calc
    norm_smooth_approximation μ (a • x + b • y)
        = Real.sqrt (‖a • x + b • y‖ ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) - μ := by
            rw [norm_smooth_approximation_apply]
    _ ≤
        (a * Real.sqrt (‖x‖ ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ)) +
          b * Real.sqrt (‖y‖ ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ))) - μ := by
          gcongr
          exact le_trans hmono hscalar
    _ = a * norm_smooth_approximation μ x + b * norm_smooth_approximation μ y := by
          set sx : ℝ := Real.sqrt (‖x‖ ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ))
          set sy : ℝ := Real.sqrt (‖y‖ ^ (2 : ℕ) + (μ : ℝ) ^ (2 : ℕ))
          rw [norm_smooth_approximation_apply, norm_smooth_approximation_apply]
          have habμ : a * (μ : ℝ) + b * (μ : ℝ) = (μ : ℝ) := by
            calc
              a * (μ : ℝ) + b * (μ : ℝ) = (a + b) * (μ : ℝ) := by ring
              _ = (μ : ℝ) := by rw [hab, one_mul]
          calc
            (a * sx + b * sy) - μ = (a * sx + b * sy) - (a * (μ : ℝ) + b * (μ : ℝ)) := by
              rw [habμ]
            _ = a * (sx - μ) + b * (sy - μ) := by
              ring

-- Proof sketch: transport Proposition 5.7 through the dilation `x ↦ x / μ`, then multiply by
-- `μ` and subtract the constant `μ`.
/-- The radial smoothing is globally `1 / μ`-smooth. -/
lemma norm_smooth_approximation_is_l_smooth_on :
    is_l_smooth_on
      (norm_smooth_approximation (E := E) μ)
      Set.univ
      ((1 : NNReal) / PosReal.toNNReal μ) := by
  let Aμ : E →L[ℝ] E := ((1 / (μ : ℝ)) : ℝ) • ContinuousLinearMap.id ℝ E
  have hpre :
      is_l_smooth_on
        (fun x : E ↦ Real.sqrt (1 + ‖((1 / (μ : ℝ)) • x)‖ ^ (2 : ℕ)))
        Set.univ
        (1 * ‖Aμ‖₊ ^ (2 : ℕ)) := by
    -- Proposition 5.7 supplies the base profile, and the dilation contributes `‖Aμ‖²`.
    simpa [Aμ, smul_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
      is_l_smooth_on.precompose_continuousAffineMap
        (φ := Aμ.toContinuousAffineMap)
        (L := 1)
        sqrt_one_add_sq_norm_is_l_smooth_innerProductSpace
  have hscaled :
      is_l_smooth_on
        (fun x : E ↦ (μ : ℝ) * Real.sqrt (1 + ‖((1 / (μ : ℝ)) • x)‖ ^ (2 : ℕ)) - μ)
        Set.univ
        (Real.toNNReal (μ : ℝ) * (1 * ‖Aμ‖₊ ^ (2 : ℕ))) := by
    -- Outer multiplication by `μ` scales the Lipschitz constant once, and the shift `-μ`
    -- leaves it unchanged.
    exact is_l_smooth_on.const_mul_sub_const
      (μ : ℝ) (μ : ℝ) (le_of_lt (PosReal.coe_pos μ)) hpre
  have hAμ_norm_le : ‖Aμ‖ ≤ (μ : ℝ)⁻¹ := by
    -- The dilation `x ↦ x / μ` has operator norm at most `1 / μ`, with equality in the
    -- nontrivial case and a smaller norm in the trivial case.
    calc
      ‖Aμ‖ = ‖(1 / (μ : ℝ))‖ * ‖ContinuousLinearMap.id ℝ E‖ := by
            change ‖((1 / (μ : ℝ)) • ContinuousLinearMap.id ℝ E)‖ =
              ‖(1 / (μ : ℝ))‖ * ‖ContinuousLinearMap.id ℝ E‖
            rw [norm_smul]
      _ ≤ (μ : ℝ)⁻¹ * 1 := by
            rw [Real.norm_of_nonneg (le_of_lt (one_div_pos.mpr (PosReal.coe_pos μ)))]
            have hid_le : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 :=
              ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
            simpa [one_div] using
              mul_le_mul_of_nonneg_left hid_le (le_of_lt (one_div_pos.mpr (PosReal.coe_pos μ)))
      _ = (μ : ℝ)⁻¹ := by ring
  have hconst_le :
      Real.toNNReal (μ : ℝ) * ‖Aμ‖₊ ^ (2 : ℕ) ≤
        (1 : NNReal) / PosReal.toNNReal μ := by
    -- The transported constant is bounded above by `1 / μ`.
    have hbound_real :
        (((Real.toNNReal (μ : ℝ) * ‖Aμ‖₊ ^ (2 : ℕ) : NNReal) : ℝ)) ≤
          ((((1 : NNReal) / PosReal.toNNReal μ : NNReal) : ℝ)) := by
      have hμ_nonneg : 0 ≤ (μ : ℝ) := le_of_lt (PosReal.coe_pos μ)
      have hAμ_sq_le : ‖Aμ‖ ^ (2 : ℕ) ≤ ((μ : ℝ)⁻¹) ^ (2 : ℕ) := by
        nlinarith [hAμ_norm_le, norm_nonneg Aμ]
      have hμ_ne : (μ : ℝ) ≠ 0 := ne_of_gt (PosReal.coe_pos μ)
      calc
        (((Real.toNNReal (μ : ℝ) * ‖Aμ‖₊ ^ (2 : ℕ) : NNReal) : ℝ))
            = (μ : ℝ) * ‖Aμ‖ ^ (2 : ℕ) := by
                simp [Real.toNNReal_of_nonneg hμ_nonneg]
        _ ≤ (μ : ℝ) * ((μ : ℝ)⁻¹) ^ (2 : ℕ) := by
              gcongr
        _ = (μ : ℝ)⁻¹ := by
              field_simp [hμ_ne]
        _ = ((((1 : NNReal) / PosReal.toNNReal μ : NNReal) : ℝ)) := by
              simp [PosReal.coe_toNNReal, div_eq_mul_inv]
    exact_mod_cast hbound_real
  -- Route correction: finish by rewriting the target function to the transported Chapter 5 profile.
  have hsmooth :
      is_l_smooth_on
        (fun x : E ↦ (μ : ℝ) * Real.sqrt (1 + ‖((1 / (μ : ℝ)) • x)‖ ^ (2 : ℕ)) - μ)
        Set.univ
        ((1 : NNReal) / PosReal.toNNReal μ) :=
    is_l_smooth_on.mono hscaled (by simpa [one_mul] using hconst_le)
  have hfun :
      norm_smooth_approximation (E := E) μ =
        (fun x : E ↦ (μ : ℝ) * Real.sqrt (1 + ‖((1 / (μ : ℝ)) • x)‖ ^ (2 : ℕ)) - μ) := by
    funext x
    exact norm_smooth_approximation_eq_rescaled_sqrt_one_add_sq_norm (μ := μ) x
  simpa [hfun] using hsmooth


-- Proof sketch: verify the lower and upper approximation bounds directly from
-- `√(‖x‖² + μ²) ≤ ‖x‖ + μ` and `‖x‖ ≤ √(‖x‖² + μ²)`, then rewrite
-- `norm_smooth_approximation μ` as
-- `μ * (fun z ↦ √(1 + ‖z‖²)) (x / μ) - μ` and combine Proposition 5.7 with the
-- standard smoothness scaling rule.
/-- The canonical radial smoothing `x ↦ √(‖x‖² + μ²) - μ` is a `1 / μ`-smooth approximation of
the ambient norm with parameters `(1, 1)`. -/
theorem norm_smooth_approximation_is_smooth_approximation
    (μ : PosReal) :
    IsSmoothApproximation
      (fun x : E ↦ ‖x‖)
      (norm_smooth_approximation μ) 1 1 μ := by
  refine
    { convex := norm_smooth_approximation_convexOn (μ := μ)
      lower_le := ?_
      upper_le := ?_
      smooth := norm_smooth_approximation_is_l_smooth_on (μ := μ) }
  · intro x
    -- The lower comparison is the first half of the pointwise square-root bounds.
    exact (norm_smooth_approximation_bounds (μ := μ) x).1
  · intro x
    -- The upper comparison is the second half of the same bound pair.
    simpa using (norm_smooth_approximation_bounds (μ := μ) x).2

-- Proof sketch: combine the companion approximation theorem for
-- `norm_smooth_approximation μ` with the convexity of the ambient norm,
-- then use that same companion theorem for each positive parameter `μ` in the existential clause
-- of `is_smoothable`.
/-- On a proper real inner-product space, the norm is `(1, 1)`-smoothable via the radial family. -/
theorem norm_is_one_one_smoothable :
    is_smoothable (fun x : E ↦ ‖x‖) 1 1 := by
  intro μ
  -- The smoothing family from the previous theorem witnesses the existential clause directly.
  refine ⟨norm_smooth_approximation μ, ?_⟩
  exact norm_smooth_approximation_is_smooth_approximation μ

end
