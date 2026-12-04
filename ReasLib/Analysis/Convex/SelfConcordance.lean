/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
-/

module

public import ReasLib.Analysis.Calculus.DiagonalFDeriv
public import ReasLib.Analysis.Calculus.Gradient.DirectionalSlice
public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import ReasLib.Analysis.Convex.Hessian.Operator
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.NNReal.Basic
import ReasLib.Analysis.Calculus.Gradient.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Self-concordant functions and barriers

For a convex `C³` function on an open domain, self-concordance bounds the
absolute third directional derivative by `2M` times the cube of the local
Hessian norm. Standard self-concordance uses `M = 1`. The module proves
Hessian positivity and gives rules for positive scaling and weighted sums.

A self-concordant barrier with parameter `ν` also bounds twice the gradient
pairing minus the Hessian quadratic form by `ν` in every direction. Barrier
parameters add when summing barriers on the intersection of their domains.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

public section

noncomputable section

namespace ConvexAnalysis

open scoped Gradient Topology

variable {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]

/-- The Hessian local norm of `u` for `f` at `x` is the square root of the Hessian quadratic form. -/
@[expose] def hessianLocalNorm (f : E₁ → ℝ) (x u : E₁) : ℝ :=
  Real.sqrt (inner ℝ u (hessian f x u))

namespace HessianLocalNorm

/-- Notation for the Hessian local norm of `u` at `x` for `f`. -/
scoped notation:max "‖" u "‖[" f "; " x "]" => hessianLocalNorm f x u

end HessianLocalNorm

open scoped HessianLocalNorm

-- Proof sketch: unfold `hessianLocalNorm`.
/-- The Hessian local norm is the square root of the Hessian quadratic form. -/
theorem hessianLocalNorm_def (f : E₁ → ℝ) (x u : E₁) :
    ‖u‖[f; x] = Real.sqrt (inner ℝ u (hessian f x u)) :=
  rfl

/-- If `f` is `C²` at `g x`, then the Hessian local norm for the continuous affine pullback
`f ∘ g` at `x` along `u` equals the local norm for `f` at `g x` along `g.contLinear u`. -/
theorem _root_.hessianLocalNorm_comp_affine
    {E : Type*} {E₁ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    (f : E₁ → ℝ) (g : E →ᴬ[ℝ] E₁) (x u : E) (hf : ContDiffAt ℝ 2 f (g x)) :
    ConvexAnalysis.hessianLocalNorm (f ∘ g) x u =
      ConvexAnalysis.hessianLocalNorm f (g x) (g.contLinear u) := by
  simp only [ConvexAnalysis.hessianLocalNorm_def, hessianQuadraticForm_comp_affine f g x u hf]

/-- The Hessian local norm is always nonnegative. -/
theorem hessianLocalNorm_nonneg (f : E₁ → ℝ) (x u : E₁) :
    0 ≤ ‖u‖[f; x] := by
  rw [hessianLocalNorm_def]
  exact Real.sqrt_nonneg _

/-- For a positive Hessian, the absolute mixed pairing of two directions is bounded by
the product of their Hessian local norms. -/
theorem abs_inner_hessian_le_localNorm_mul
    {f : E₁ → ℝ} {x u v : E₁} (hH : (hessian f x).IsPositive) :
    |inner ℝ (hessian f x u) v| ≤ ‖u‖[f; x] * ‖v‖[f; x] := by
  let B : LinearMap.BilinForm ℝ E₁ := ((innerSL ℝ).comp (hessian f x)).toBilinForm
  have hB_nonneg (a : E₁) : 0 ≤ B a a := hH.inner_nonneg_left a
  have hB_symm : LinearMap.IsSymm B := by
    rw [← LinearMap.BilinForm.isSymm_iff]
    exact ⟨fun a b ↦ (hH.isSymmetric a b).trans (real_inner_comm _ _)⟩
  have hsq := B.apply_sq_le_of_symm hB_nonneg hB_symm u v
  change inner ℝ (hessian f x u) v ^ 2 ≤
    inner ℝ (hessian f x u) u * inner ℝ (hessian f x v) v at hsq
  have hdiag (a : E₁) : ‖a‖[f; x] ^ 2 = inner ℝ (hessian f x a) a := by
    rw [hessianLocalNorm_def, Real.sq_sqrt (hH.inner_nonneg_right a)]
    exact real_inner_comm _ _
  rw [← hdiag u, ← hdiag v, ← mul_pow] at hsq
  exact le_of_sq_le_sq (by simpa only [sq_abs] using hsq)
    (mul_nonneg (hessianLocalNorm_nonneg f x u) (hessianLocalNorm_nonneg f x v))

/-- The local squared norm σ₃ of a direction at a point is the square of its Hessian local norm. -/
abbrev sigmaThree (F : E₁ → ℝ) (x h : E₁) : ℝ :=
  ‖h‖[F; x] ^ (2 : ℕ)

/-- Expanding `sigmaThree F x h` gives the square of the canonical Hessian local norm. -/
theorem sigmaThree_def (F : E₁ → ℝ) (x h : E₁) :
    sigmaThree F x h = ‖h‖[F; x] ^ (2 : ℕ) :=
  rfl

/-- The local squared norm `sigmaThree F x h` is always nonnegative. -/
theorem sigmaThree_nonneg (F : E₁ → ℝ) (x h : E₁) :
    0 ≤ sigmaThree F x h :=
  sq_nonneg ‖h‖[F; x]

/-- Taking the square root of the local squared norm recovers the canonical Hessian local norm. -/
@[simp] theorem sqrt_sigmaThree (F : E₁ → ℝ) (x h : E₁) :
    Real.sqrt (sigmaThree F x h) = ‖h‖[F; x] :=
  Real.sqrt_sq (hessianLocalNorm_nonneg F x h)

/-- Under the standard pointwise nonnegativity hypothesis on the Hessian quadratic form,
`sigmaThree F x h` agrees with that quadratic form. -/
theorem sigmaThree_eq_inner_hessian
    (F : E₁ → ℝ) (x h : E₁) (hh : 0 ≤ inner ℝ h (hessian F x h)) :
    sigmaThree F x h = inner ℝ h (hessian F x h) := by
  simpa [sigmaThree, hessianLocalNorm_def] using Real.sq_sqrt hh

/-- The Hessian local norm is even in the direction argument. -/
@[simp] theorem hessianLocalNorm_neg (f : E₁ → ℝ) (x u : E₁) :
    ‖-u‖[f; x] = ‖u‖[f; x] := by
  rw [hessianLocalNorm_def, hessianLocalNorm_def]
  congr 1
  simp

/-- The Hessian local norm scales linearly under nonnegative scalar multiplication. -/
theorem hessianLocalNorm_smul_of_nonneg
    {f : E₁ → ℝ} {x u : E₁} {a : ℝ} (ha : 0 ≤ a) :
    ‖a • u‖[f; x] = a * ‖u‖[f; x] := by
  have hquad : inner ℝ (a • u) (hessian f x (a • u)) =
      a ^ 2 * inner ℝ u (hessian f x u) := by
    simp [inner_smul_left, inner_smul_right, pow_two, mul_assoc]
  rw [hessianLocalNorm_def, hquad, Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_sq_eq_abs, abs_of_nonneg ha, hessianLocalNorm_def]

/-- `f` is self-concordant with constant `M_f` on the open convex domain `dom`
when `f` is a convex `C³` function on `dom` and the third directional derivative is bounded by
`2 M_f` times the cube of the local Hessian norm. -/
structure IsSelfConcordantOnWith (dom : Set E₁) (Mf : NNReal) (f : E₁ → ℝ) : Prop where
  /-- The domain of definition is open. -/
  isOpen_domain : IsOpen dom
  /-- The objective is three-times continuously differentiable on `dom`. -/
  contDiffOn : ContDiffOn ℝ 3 f dom
  /-- The objective is convex on the domain. -/
  convexOn : ConvexOn ℝ dom f
  /-- The third directional derivative is controlled by the cube of the local Hessian norm. -/
  third_deriv_bound {x : E₁} (hx : x ∈ dom) (u : E₁) :
      |ReasLib.thirdDirectionalFDeriv f x u| ≤
        2 * (Mf : ℝ) * ‖u‖[f; x] ^ (3 : ℕ)

/-- Self-concordance on `dom` with constant `M` also holds with any larger constant `M'`. -/
def IsSelfConcordantOnWith.of_le {dom : Set E₁} {M M' : NNReal} {f : E₁ → ℝ}
    (hf : IsSelfConcordantOnWith dom M f) (hMM' : M ≤ M') :
    IsSelfConcordantOnWith dom M' f where
  isOpen_domain := hf.isOpen_domain
  contDiffOn := hf.contDiffOn
  convexOn := hf.convexOn
  third_deriv_bound {x} hx u := by
    have hM : (M : ℝ) ≤ (M' : ℝ) := NNReal.coe_le_coe.mpr hMM'
    have hu : 0 ≤ ‖u‖[f; x] := Real.sqrt_nonneg _
    exact (hf.third_deriv_bound hx u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num))
        (pow_nonneg hu 3))

namespace IsSelfConcordantOnWith

variable {dom : Set E₁} {Mf : NNReal} {f : E₁ → ℝ}

/-- A self-concordant function has convex domain. -/
theorem convex_domain (h : IsSelfConcordantOnWith dom Mf f) : Convex ℝ dom :=
  h.convexOn.1

-- Openness is unchanged, and positive scaling preserves regularity and convexity.
-- The third directional derivative scales by α and the Hessian local norm by √α.
/-- If `f` is self-concordant on `dom` with constant `Mf`, multiplying its values by a
positive scalar `α` preserves self-concordance on the same domain with constant `Mf / √α`. -/
theorem pos_smul (h : IsSelfConcordantOnWith dom Mf f) (α : NNRealˣ) :
    IsSelfConcordantOnWith dom (Mf / NNReal.sqrt α) ((α : ℝ) • f) := by
  have hα : 0 < (α : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero α))
  refine ⟨h.isOpen_domain, h.contDiffOn.const_smul (α : ℝ),
    h.convexOn.smul hα.le, ?_⟩
  intro x hx u
  have hC3 : ContDiffAt ℝ 3 f x := h.contDiffOn.contDiffAt (h.isOpen_domain.mem_nhds hx)
  have hC2 : ContDiffAt ℝ 2 f x := hC3.of_le (by norm_num)
  have hthird :
      ReasLib.thirdDirectionalFDeriv ((α : ℝ) • f) x u =
        (α : ℝ) * ReasLib.thirdDirectionalFDeriv f x u := by
    change iteratedFDeriv ℝ 3 ((α : ℝ) • f) x (fun _ ↦ u) = _
    rw [iteratedFDeriv_const_smul_apply hC3]
    rfl
  have hquadratic :
      inner ℝ u (hessian ((α : ℝ) • f) x u) =
        (α : ℝ) * inner ℝ u (hessian f x u) := by
    rw [← real_inner_comm u (hessian ((α : ℝ) • f) x u),
      ← real_inner_comm u (hessian f x u), hessian_apply_inner, hessian_apply_inner,
      iteratedFDeriv_const_smul_apply hC2]
    rfl
  have hnorm : ‖u‖[(α : ℝ) • f; x] = Real.sqrt (α : ℝ) * ‖u‖[f; x] := by
    rw [hessianLocalNorm_def, hessianLocalNorm_def, hquadratic, Real.sqrt_mul hα.le]
  calc
    |ReasLib.thirdDirectionalFDeriv ((α : ℝ) • f) x u|
        = (α : ℝ) * |ReasLib.thirdDirectionalFDeriv f x u| := by
            rw [hthird, abs_mul, abs_of_nonneg hα.le]
    _ ≤ (α : ℝ) * (2 * (Mf : ℝ) * ‖u‖[f; x] ^ (3 : ℕ)) :=
      mul_le_mul_of_nonneg_left (h.third_deriv_bound hx u) hα.le
    _ = 2 * ((Mf / NNReal.sqrt α : NNReal) : ℝ) * ‖u‖[(α : ℝ) • f; x] ^ (3 : ℕ) := by
      rw [hnorm, NNReal.coe_div, Real.coe_sqrt, mul_pow,
        show Real.sqrt (α : ℝ) ^ 3 = (α : ℝ) * Real.sqrt (α : ℝ) by
          rw [pow_succ, Real.sq_sqrt hα.le]]
      field_simp [Real.sqrt_ne_zero'.2 hα]

/-- The Hessian of a self-concordant function is positive at each point of its domain. -/
theorem hessian_isPositive (h : IsSelfConcordantOnWith dom Mf f) {x : E₁} (hx : x ∈ dom) :
    (hessian f x).IsPositive := by
  have hC2 : ContDiffOn ℝ 2 f dom := h.contDiffOn.of_le (by norm_num)
  exact (Hessian.convexOn_iff_hessian_isPositive h.isOpen_domain h.convex_domain hC2).1
    h.convexOn x hx

/-- The Hessian quadratic form of a self-concordant function is nonnegative on its domain. -/
theorem hessian_posSemidef (h : IsSelfConcordantOnWith dom Mf f) {x : E₁} (hx : x ∈ dom)
    (u : E₁) : 0 ≤ inner ℝ u (hessian f x u) := by
  rw [real_inner_comm]
  exact (h.hessian_isPositive hx).inner_nonneg_left u

/-- The Hessian of a sum at a point in two open domains is the sum of the Hessians
when each summand is `C²` on its domain. -/
private theorem hessian_add_at
    {dom₁ dom₂ : Set E₁} {g₁ g₂ : E₁ → ℝ} {x : E₁}
    (hg₁ : ContDiffOn ℝ 2 g₁ dom₁) (hopen₁ : IsOpen dom₁) (hx₁ : x ∈ dom₁)
    (hg₂ : ContDiffOn ℝ 2 g₂ dom₂) (hopen₂ : IsOpen dom₂) (hx₂ : x ∈ dom₂) :
    hessian (g₁ + g₂) x = hessian g₁ x + hessian g₂ x := by
  have hgrad_nhds :
      (fun y ↦ ∇ (g₁ + g₂) y) =ᶠ[𝓝 x] fun y ↦ ∇ g₁ y + ∇ g₂ y := by
    filter_upwards [hopen₁.mem_nhds hx₁, hopen₂.mem_nhds hx₂] with y hy₁ hy₂
    exact gradient_add
      ((hg₁.contDiffAt (hopen₁.mem_nhds hy₁)).differentiableAt (by norm_num))
      ((hg₂.contDiffAt (hopen₂.mem_nhds hy₂)).differentiableAt (by norm_num))
  have hgrad₁ := (hg₁.contDiffAt (hopen₁.mem_nhds hx₁)).differentiableAt_gradient_of_two
  have hgrad₂ := (hg₂.contDiffAt (hopen₂.mem_nhds hx₂)).differentiableAt_gradient_of_two
  simp only [hessian_def]
  rw [hgrad_nhds.fderiv_eq, fderiv_fun_add hgrad₁ hgrad₂]

/-- The sum of two nonnegative cubes is at most the cube of their Euclidean norm. -/
private theorem pow_three_sum_le_hypot_cube
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (3 : Nat) + b ^ (3 : Nat) ≤
      (a ^ (2 : Nat) + b ^ (2 : Nat)) * Real.sqrt (a ^ (2 : Nat) + b ^ (2 : Nat)) := by
  have ha_le :
      a ≤ Real.sqrt (a ^ (2 : Nat) + b ^ (2 : Nat)) := by
    have hsquare : a ^ (2 : Nat) ≤ a ^ (2 : Nat) + b ^ (2 : Nat) := by
      nlinarith [sq_nonneg b]
    have hsqrt :
        Real.sqrt (a ^ (2 : Nat)) ≤ Real.sqrt (a ^ (2 : Nat) + b ^ (2 : Nat)) :=
      Real.sqrt_le_sqrt hsquare
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg ha] using hsqrt
  have hb_le :
      b ≤ Real.sqrt (a ^ (2 : Nat) + b ^ (2 : Nat)) := by
    have hsquare : b ^ (2 : Nat) ≤ a ^ (2 : Nat) + b ^ (2 : Nat) := by
      nlinarith [sq_nonneg a]
    have hsqrt :
        Real.sqrt (b ^ (2 : Nat)) ≤ Real.sqrt (a ^ (2 : Nat) + b ^ (2 : Nat)) :=
      Real.sqrt_le_sqrt hsquare
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hb] using hsqrt
  -- Each cube is at most its square times the common hypotenuse factor.
  calc
    a ^ 3 + b ^ 3 ≤
        a ^ 2 * Real.sqrt (a ^ 2 + b ^ 2) + b ^ 2 * Real.sqrt (a ^ 2 + b ^ 2) := by
      simpa only [pow_succ _ 2] using
        add_le_add (mul_le_mul_of_nonneg_left ha_le (sq_nonneg a))
          (mul_le_mul_of_nonneg_left hb_le (sq_nonneg b))
    _ = _ := (add_mul _ _ _).symm

/-- If two functions are self-concordant on their respective domains, their pointwise sum is
self-concordant on the intersection with the maximum of their constants. -/
theorem add
    {dom₁ dom₂ : Set E₁} {M₁ M₂ : NNReal} {f₁ f₂ : E₁ → ℝ}
    (h₁ : IsSelfConcordantOnWith dom₁ M₁ f₁)
    (h₂ : IsSelfConcordantOnWith dom₂ M₂ f₂) :
    IsSelfConcordantOnWith (dom₁ ∩ dom₂) (max M₁ M₂) (f₁ + f₂) := by
  have hconv := h₁.convex_domain.inter h₂.convex_domain
  refine ⟨h₁.isOpen_domain.inter h₂.isOpen_domain,
    (h₁.contDiffOn.mono Set.inter_subset_left).add (h₂.contDiffOn.mono Set.inter_subset_right),
    (h₁.convexOn.subset Set.inter_subset_left hconv).add
      (h₂.convexOn.subset Set.inter_subset_right hconv), ?_⟩
  intro x hx u
  have hcont₁ : ContDiffAt ℝ 3 f₁ x := h₁.contDiffOn.contDiffAt (h₁.isOpen_domain.mem_nhds hx.1)
  have hcont₂ : ContDiffAt ℝ 3 f₂ x := h₂.contDiffOn.contDiffAt (h₂.isOpen_domain.mem_nhds hx.2)
  have hthird :
      ReasLib.thirdDirectionalFDeriv (f₁ + f₂) x u =
        ReasLib.thirdDirectionalFDeriv f₁ x u + ReasLib.thirdDirectionalFDeriv f₂ x u := by
    simp only [ReasLib.thirdDirectionalFDeriv, iteratedFDeriv_add_apply hcont₁ hcont₂,
      add_apply]
  have hhess :=
    hessian_add_at (h₁.contDiffOn.of_le (by norm_num)) h₁.isOpen_domain hx.1
      (h₂.contDiffOn.of_le (by norm_num)) h₂.isOpen_domain hx.2
  have hquad :
      inner ℝ u (hessian (f₁ + f₂) x u) =
        inner ℝ u (hessian f₁ x u) + inner ℝ u (hessian f₂ x u) := by
    rw [hhess, add_apply, inner_add_right]
  have hquad₁ := h₁.hessian_posSemidef hx.1 u
  have hquad₂ := h₂.hessian_posSemidef hx.2 u
  have hquad_sum : 0 ≤ inner ℝ u (hessian (f₁ + f₂) x u) := by
    rw [hquad]
    exact add_nonneg hquad₁ hquad₂
  have hnorm_sq : sigmaThree (f₁ + f₂) x u = sigmaThree f₁ x u + sigmaThree f₂ x u := by
    rw [sigmaThree_eq_inner_hessian _ _ _ hquad_sum,
      sigmaThree_eq_inner_hessian _ _ _ hquad₁, sigmaThree_eq_inner_hessian _ _ _ hquad₂, hquad]
  have hcubes : ‖u‖[f₁; x] ^ 3 + ‖u‖[f₂; x] ^ 3 ≤ ‖u‖[f₁ + f₂; x] ^ 3 := by
    calc
      ‖u‖[f₁; x] ^ 3 + ‖u‖[f₂; x] ^ 3 ≤
          (sigmaThree f₁ x u + sigmaThree f₂ x u) *
            Real.sqrt (sigmaThree f₁ x u + sigmaThree f₂ x u) :=
        pow_three_sum_le_hypot_cube (hessianLocalNorm_nonneg f₁ x u)
          (hessianLocalNorm_nonneg f₂ x u)
      _ = ‖u‖[f₁ + f₂; x] ^ 3 := by
        rw [← hnorm_sq, sqrt_sigmaThree, sigmaThree_def, pow_succ _ 2]
  have hbound₁ := (h₁.of_le (le_max_left M₁ M₂)).third_deriv_bound hx.1 u
  have hbound₂ := (h₂.of_le (le_max_right M₁ M₂)).third_deriv_bound hx.2 u
  rw [hthird]
  calc
    _ ≤ |ReasLib.thirdDirectionalFDeriv f₁ x u| + |ReasLib.thirdDirectionalFDeriv f₂ x u| :=
      abs_add_le _ _
    _ ≤ 2 * (↑(max M₁ M₂) : ℝ) * ‖u‖[f₁; x] ^ 3 +
        2 * (↑(max M₁ M₂) : ℝ) * ‖u‖[f₂; x] ^ 3 :=
      add_le_add hbound₁ hbound₂
    _ = 2 * (↑(max M₁ M₂) : ℝ) * (‖u‖[f₁; x] ^ 3 + ‖u‖[f₂; x] ^ 3) :=
      (mul_add _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hcubes (by positivity)

/-- If `f₁` and `f₂` are self-concordant on `dom₁` and `dom₂` with constants `M₁` and `M₂`,
then their weighted sum with positive weights `α` and `β` is self-concordant on
`dom₁ ∩ dom₂` with constant `max (M₁ / √α) (M₂ / √β)`. -/
theorem weightedSum
    {dom₁ dom₂ : Set E₁} {M₁ M₂ : NNReal} {f₁ f₂ : E₁ → ℝ}
    (h₁ : IsSelfConcordantOnWith dom₁ M₁ f₁)
    (h₂ : IsSelfConcordantOnWith dom₂ M₂ f₂) (α β : NNRealˣ) :
    IsSelfConcordantOnWith (dom₁ ∩ dom₂)
      (max (M₁ / NNReal.sqrt α) (M₂ / NNReal.sqrt β))
      ((α : ℝ) • f₁ + (β : ℝ) • f₂) :=
  (h₁.pos_smul α).add (h₂.pos_smul β)

end IsSelfConcordantOnWith

/-- `f` is self-concordant on `dom` when it is self-concordant with some nonnegative constant. -/
abbrev IsSelfConcordantOn (dom : Set E₁) (f : E₁ → ℝ) : Prop :=
  ∃ Mf : NNReal, IsSelfConcordantOnWith dom Mf f

/-- `f` is standard self-concordant on `dom` when the self-concordance constant is `1`. -/
abbrev IsStandardSelfConcordantOn (dom : Set E₁) (f : E₁ → ℝ) : Prop :=
  IsSelfConcordantOnWith dom 1 f

/-- A standard self-concordant function `F` is a `ν`-self-concordant barrier
for `dom` when, for every `x ∈ dom`, every direction `u` satisfies the barrier inequality
`2 ⟪∇F(x), u⟫ - ⟪u, ∇²F(x)u⟫ ≤ ν`. -/
structure IsSelfConcordantBarrierOnWith (dom : Set E₁) (ν : NNReal) (F : E₁ → ℝ) : Prop where
  /-- A self-concordant barrier is standard self-concordant on its open convex domain. -/
  toIsStandardSelfConcordantOn : IsStandardSelfConcordantOn dom F
  /-- The barrier parameter bounds the gradient term by the Hessian quadratic form at each point
  of the domain. -/
  barrier_parameter_bound {x : E₁} (hx : x ∈ dom) (u : E₁) :
      2 * inner ℝ (∇ F x) u - inner ℝ u (hessian F x u) ≤ (ν : ℝ)

/-- The pointwise sum of a `ν₁`-self-concordant barrier `F₁` on `dom₁` and a
`ν₂`-self-concordant barrier `F₂` on `dom₂` is a `(ν₁ + ν₂)`-self-concordant
barrier on `dom₁ ∩ dom₂`. -/
theorem IsSelfConcordantBarrierOnWith.add
    {dom₁ dom₂ : Set E₁} {ν₁ ν₂ : NNReal} {F₁ F₂ : E₁ → ℝ}
    (h₁ : IsSelfConcordantBarrierOnWith dom₁ ν₁ F₁)
    (h₂ : IsSelfConcordantBarrierOnWith dom₂ ν₂ F₂) :
    IsSelfConcordantBarrierOnWith (dom₁ ∩ dom₂) (ν₁ + ν₂) (F₁ + F₂) := by
  have hself₁ := h₁.toIsStandardSelfConcordantOn
  have hself₂ := h₂.toIsStandardSelfConcordantOn
  refine ⟨?_, ?_⟩
  · simpa only [max_self] using IsSelfConcordantOnWith.add hself₁ hself₂
  intro x hx u
  have hC₂₁ : ContDiffOn ℝ 2 F₁ dom₁ := hself₁.contDiffOn.of_le (by norm_num)
  have hC₂₂ : ContDiffOn ℝ 2 F₂ dom₂ := hself₂.contDiffOn.of_le (by norm_num)
  have hgrad : ∇ (F₁ + F₂) x = ∇ F₁ x + ∇ F₂ x :=
    gradient_add
      ((hC₂₁.contDiffAt (hself₁.isOpen_domain.mem_nhds hx.1)).differentiableAt (by norm_num))
      ((hC₂₂.contDiffAt (hself₂.isOpen_domain.mem_nhds hx.2)).differentiableAt (by norm_num))
  have hhess :=
    IsSelfConcordantOnWith.hessian_add_at hC₂₁ hself₁.isOpen_domain hx.1
      hC₂₂ hself₂.isOpen_domain hx.2
  -- The gradient and Hessian pairings split into the two summand barrier expressions.
  rw [hgrad, hhess, inner_add_left, add_apply, inner_add_right, NNReal.coe_add]
  linarith only [h₁.barrier_parameter_bound hx.1 u, h₂.barrier_parameter_bound hx.2 u]

/-- A standard self-concordant function `F` is a `ν`-self-concordant barrier on `dom` if
`∇ F s = hessian F s s` and the Hessian quadratic form in the direction `s` is at most `ν`
at every point `s ∈ dom`. -/
theorem IsSelfConcordantBarrierOnWith.of_gradient_eq_hessian_apply_self
    {dom : Set E₁} {ν : NNReal} {F : E₁ → ℝ}
    (hgradient : ∀ ⦃s : E₁⦄, s ∈ dom → ∇ F s = hessian F s s)
    (hsc : IsStandardSelfConcordantOn dom F)
    (hbound : ∀ s ∈ dom, inner ℝ s (hessian F s s) ≤ (ν : ℝ)) :
    IsSelfConcordantBarrierOnWith dom ν F := by
  refine ⟨hsc, ?_⟩
  intro s hs u
  have hpos := hsc.hessian_isPositive hs
  -- Complete the square using the nonnegative Hessian quadratic form at `u - s`.
  have hnonneg := hpos.inner_nonneg_right (u - s)
  have hcross : inner ℝ s (hessian F s u) = inner ℝ (hessian F s s) u :=
    (hpos.isSymmetric s u).symm
  simp only [map_sub, inner_sub_left, inner_sub_right, hcross] at hnonneg
  rw [real_inner_comm (hessian F s s) u] at hnonneg
  rw [hgradient hs]
  linarith [hbound s hs]

/-- At a domain point `x` of a self-concordant barrier `F`, the gradient pairs to zero
with every direction `u` in which the Hessian quadratic form vanishes. Otherwise the
directional term in the barrier inequality is unbounded on scalar multiples of `u`. -/
theorem IsSelfConcordantBarrierOnWith.inner_gradient_eq_zero_of_hessian_quadratic_eq_zero
    {dom : Set E₁} {ν : NNReal} {F : E₁ → ℝ} {x : E₁}
    (hF : IsSelfConcordantBarrierOnWith dom ν F) (hx : x ∈ dom) (u : E₁)
    (hu : inner ℝ u (hessian F x u) = 0) : inner ℝ (∇ F x) u = 0 := by
  by_contra hne
  let r : ℝ := ((ν : ℝ) + 1) / inner ℝ (∇ F x) u
  have hgrad : r * inner ℝ (∇ F x) u = (ν : ℝ) + 1 := div_mul_cancel₀ _ hne
  have hhess : inner ℝ (r • u) (hessian F x (r • u)) = 0 := by
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right, hu, mul_zero]
  have hbound := hF.barrier_parameter_bound hx (r • u)
  rw [real_inner_smul_right, hgrad, hhess, sub_zero] at hbound
  have hν : 0 ≤ (ν : ℝ) := ν.coe_nonneg
  linarith

/-- A self-concordant barrier with parameter `ν` on `dom` also has any larger
barrier parameter `ν'` on the same domain. -/
def IsSelfConcordantBarrierOnWith.of_le {dom : Set E₁} {ν ν' : NNReal} {F : E₁ → ℝ}
    (hF : IsSelfConcordantBarrierOnWith dom ν F) (hν : ν ≤ ν') :
    IsSelfConcordantBarrierOnWith dom ν' F where
  toIsStandardSelfConcordantOn := hF.toIsStandardSelfConcordantOn
  barrier_parameter_bound hx u :=
    (hF.barrier_parameter_bound hx u).trans (NNReal.coe_le_coe.mpr hν)

end ConvexAnalysis

/-- The self-concordance coefficient associated with strong convexity modulus `σ₂` and
Hessian Lipschitz bound `L₃` is the nonnegative part of `L₃ / (2 σ₂ √σ₂)`. -/
@[expose] def strongConvexSelfConcordanceConstant (σ2 : ℝ) (L3 : NNReal) : NNReal :=
  Real.toNNReal ((L3 : ℝ) / (2 * σ2 * Real.sqrt σ2))

/-- For a positive modulus `σ₂`, the real value of the self-concordance coefficient is
`L₃ / (2 σ₂ √σ₂)`. -/
theorem coe_strongConvexSelfConcordanceConstant
    {σ2 : ℝ} {L3 : NNReal} (hσ2 : 0 < σ2) :
    (strongConvexSelfConcordanceConstant σ2 L3 : ℝ) =
      (L3 : ℝ) / (2 * σ2 * Real.sqrt σ2) := by
  have hnonneg : 0 ≤ (L3 : ℝ) / (2 * σ2 * Real.sqrt σ2) := by
    positivity
  exact Real.coe_toNNReal _ hnonneg

/-- For a positive modulus `σ₂`, twice the real self-concordance coefficient is
`L₃ / (σ₂ √σ₂)`. -/
theorem two_mul_coe_strongConvexSelfConcordanceConstant
    {σ2 : ℝ} {L3 : NNReal} (hσ2 : 0 < σ2) :
    2 * (strongConvexSelfConcordanceConstant σ2 L3 : ℝ) =
      (L3 : ℝ) / (σ2 * Real.sqrt σ2) := by
  rw [coe_strongConvexSelfConcordanceConstant hσ2]
  have hsqrt : Real.sqrt σ2 ≠ 0 := Real.sqrt_ne_zero'.2 hσ2
  field_simp [hσ2.ne', hsqrt]
