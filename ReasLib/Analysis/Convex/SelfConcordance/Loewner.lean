/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz
public import ReasLib.Analysis.Calculus.LineDeriv.Iterated
public import ReasLib.Analysis.Convex.SelfConcordance
public import ReasLib.Analysis.Convex.DikinEllipsoid
import ReasLib.Analysis.Convex.HessianLocalNormSlice
import ReasLib.Analysis.Convex.StrongConvex.Hessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hessian comparison for self-concordant functions

The diagonal cubic bound on the third derivative implies the full
trilinear bound in the Hessian local seminorm, including directions
of zero local seminorm. For convex `C³` functions on an open domain,
self-concordance is equivalent to an upper bound on the directional
Hessian derivative in Loewner order. Along a segment, the Hessians at
the endpoints are comparable with factors `(1 - M * r)^2` and its
reciprocal when the displacement has local norm `r < 1 / M`. Global
strong convexity together with a Lipschitz Hessian also gives an
explicit self-concordance constant.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapter 5.
-/

public section

noncomputable section

namespace ConvexAnalysis

open scoped HessianLocalNorm
open Filter Set
open scoped Topology

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {dom : Set E} {Mf : NNReal} {f : E → ℝ}

/-- When the Hessian quadratic form is nonnegative, the square of the
local norm rewrites back to that quadratic form. -/
private lemma sq_hessianLocalNorm_eq_inner_of_nonneg
    {f : E → ℝ} {x u : E} (hquad : 0 ≤ inner ℝ u (hessian f x u)) :
    ‖u‖[f; x] ^ (2 : ℕ) = inner ℝ u (hessian f x u) := by
  -- Expand the local norm and use `sqrt(x)^2 = x` on the nonnegative Hessian quadratic form.
  simpa [hessianLocalNorm_def] using Real.sq_sqrt hquad

/-- Under `C³` regularity, the third iterated derivative is symmetric
in its first two arguments. -/
private lemma iteratedFDeriv_three_swap12_at
    {f : E → ℝ} {x u₁ u₂ u₃ : E} (hcontAt : ContDiffAt ℝ 3 f x) :
    iteratedFDeriv ℝ 3 f x ![u₁, u₂, u₃] =
      iteratedFDeriv ℝ 3 f x ![u₂, u₁, u₃] := by
  let g : E → E →L[ℝ] ℝ := fderiv ℝ f
  -- View the third derivative as the second derivative of `fderiv ℝ f`, then invoke symmetry of
  -- second derivatives for the intermediate operator-valued map.
  have hgcont : ContDiffAt ℝ 2 g x := by
    simpa [g] using hcontAt.fderiv_right (m := 2) (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hgsymm : IsSymmSndFDerivAt ℝ g x := hgcont.isSymmSndFDerivAt (by simp)
  have hswap :
      (fderiv ℝ (fderiv ℝ g) x u₁ u₂) u₃ =
        (fderiv ℝ (fderiv ℝ g) x u₂ u₁) u₃ := by
    exact congrArg (fun L : E →L[ℝ] ℝ => L u₃) (hgsymm.eq u₁ u₂)
  rw [iteratedFDeriv_succ_apply_right (n := 2), iteratedFDeriv_succ_apply_right (n := 2)]
  have hinit (a b c : E) : Fin.init ![a, b, c] = ![a, b] := by
    ext i
    fin_cases i <;> rfl
  have hlast (a b c : E) : ![a, b, c] (Fin.last 2) = c := rfl
  simp only [hinit, hlast, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact hswap

/-- Under `C³` regularity, the third iterated derivative is symmetric
in its last two arguments. -/
private lemma iteratedFDeriv_three_swap23_at
    {f : E → ℝ} {x u₁ u₂ u₃ : E} (hcontAt : ContDiffAt ℝ 3 f x) :
    iteratedFDeriv ℝ 3 f x ![u₁, u₂, u₃] =
      iteratedFDeriv ℝ 3 f x ![u₁, u₃, u₂] := by
  obtain ⟨u, hu, hcontOn⟩ :=
    hcontAt.contDiffOn (m := 3) (by simp) (by intro h; simp at h)
  obtain ⟨s, hs_sub, hs_open, hxs⟩ := mem_nhds_iff.mp hu
  have hs_contOn : ContDiffOn ℝ 3 f s := hcontOn.mono hs_sub
  let c : E → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ := iteratedFDeriv ℝ 2 f
  -- The second derivative is symmetric at nearby points, so the antisymmetric part vanishes on a
  -- neighborhood of `x`, and therefore so does its derivative at `x`.
  have hvanish :
      (fun y ↦ c y ![u₂, u₃] - c y ![u₃, u₂]) =ᶠ[nhds x] fun _ ↦ 0 := by
    filter_upwards [hs_open.mem_nhds hxs] with y hy
    have hycont : ContDiffAt ℝ 2 f y := by
      exact (hs_contOn.of_le (by norm_num)).contDiffAt (hs_open.mem_nhds hy)
    have hysymm : IsSymmSndFDerivAt ℝ f y := hycont.isSymmSndFDerivAt (by simp)
    have hyEq : iteratedFDeriv ℝ 2 f y ![u₂, u₃] = iteratedFDeriv ℝ 2 f y ![u₃, u₂] :=
      IsSymmSndFDerivAt.iteratedFDeriv_cons (hf := hysymm)
    simpa [c, hyEq]
  have hc_diff : DifferentiableAt ℝ c x := by
    have hc_contDiff : ContDiffAt ℝ 1 c x := by
      exact hcontAt.iteratedFDeriv_right (m := 1) (i := 2)
        (by norm_num : (1 : WithTop ℕ∞) + 2 ≤ 3)
    exact hc_contDiff.differentiableAt one_ne_zero
  have hderivZero :
      fderiv ℝ (fun y ↦ c y ![u₂, u₃] - c y ![u₃, u₂]) x = 0 := by
    -- Replace the function by the eventually equal constant zero function.
    rw [hvanish.fderiv_eq]
    simp
  have hderivEval :
      ((fderiv ℝ c x).flipMultilinear ![u₂, u₃]) u₁ =
        ((fderiv ℝ c x).flipMultilinear ![u₃, u₂]) u₁ := by
    have hzeroApplied :
        (fderiv ℝ (fun y ↦ c y ![u₂, u₃] - c y ![u₃, u₂]) x) u₁ = 0 := by
      simpa using congrArg (fun L : E →L[ℝ] ℝ => L u₁) hderivZero
    have h23diff : DifferentiableAt ℝ (fun y ↦ c y ![u₂, u₃]) x :=
      hc_diff.continuousMultilinear_apply_const ![u₂, u₃]
    have h32diff : DifferentiableAt ℝ (fun y ↦ c y ![u₃, u₂]) x :=
      hc_diff.continuousMultilinear_apply_const ![u₃, u₂]
    have hzeroApplied' :
        (((fderiv ℝ c x).flipMultilinear ![u₂, u₃] -
            (fderiv ℝ c x).flipMultilinear ![u₃, u₂]) u₁) = 0 := by
      rw [← fderiv_continuousMultilinear_apply_const hc_diff,
        ← fderiv_continuousMultilinear_apply_const hc_diff,
        ← fderiv_sub h23diff h32diff]
      exact hzeroApplied
    exact sub_eq_zero.mp hzeroApplied'
  rw [iteratedFDeriv_succ_apply_left (n := 2), iteratedFDeriv_succ_apply_left (n := 2)]
  exact hderivEval

/-- The Hessian-direction operator is symmetric in its last two
slots. -/
private lemma third_derivative_operator_isSymmetric
    {f : E → ℝ} {x d : E} (hcontAt : ContDiffAt ℝ 3 f x) :
    (fderiv ℝ (hessian f) x d).IsSymmetric := by
  intro v w
  change inner ℝ ((fderiv ℝ (hessian f) x d) v) w =
    inner ℝ v ((fderiv ℝ (hessian f) x d) w)
  calc
    _ = iteratedFDeriv ℝ 3 f x ![d, v, w] := fderiv_hessian_apply_inner hcontAt
    _ = iteratedFDeriv ℝ 3 f x ![d, w, v] := iteratedFDeriv_three_swap23_at hcontAt
    _ = _ := (fderiv_hessian_apply_inner hcontAt (d := d) (w := w) (v := v)).symm.trans
      (real_inner_comm _ _)

/-- The Hessian bilinear form at `x`, written in the operator-first
convention used by the positive-operator API. -/
private def hessianBilinAt (f : E → ℝ) (x : E) : LinearMap.BilinForm ℝ E :=
  ((innerSL ℝ).comp (hessian f x)).toBilinForm

/-- Evaluating `hessianBilinAt` pairs the Hessian image of the first
argument with the second argument. -/
private lemma hessianBilinAt_apply (f : E → ℝ) (x u v : E) :
    hessianBilinAt f x u v = inner ℝ (hessian f x u) v :=
  rfl

/-- A zero Hessian local norm is equivalent to vanishing under the
Hessian operator itself. -/
private lemma hessian_localRadical_iff_hessian_eq_zero
    {f : E → ℝ} {x u : E} (hxPos : (hessian f x).IsPositive) :
    ‖u‖[f; x] = 0 ↔ hessian f x u = 0 := by
  let B : LinearMap.BilinForm ℝ E := hessianBilinAt f x
  have hB_nonneg : ∀ a : E, 0 ≤ (B a) a := by
    intro a
    simpa only [B, hessianBilinAt_apply] using hxPos.inner_nonneg_left a
  have hB_symm : LinearMap.IsSymm B := by
    rw [← LinearMap.BilinForm.isSymm_iff]
    refine ⟨fun a b ↦ ?_⟩
    change inner ℝ (hessian f x a) b = inner ℝ (hessian f x b) a
    exact (hxPos.isSymmetric a b).trans (real_inner_comm _ _)
  constructor
  · intro hu
    have hu_quad_nonneg : 0 ≤ inner ℝ u (hessian f x u) := hxPos.inner_nonneg_right u
    have hu_sq :
        ‖u‖[f; x] ^ (2 : ℕ) = inner ℝ u (hessian f x u) :=
      sq_hessianLocalNorm_eq_inner_of_nonneg (f := f) (x := x) (u := u) hu_quad_nonneg
    have hu_quad : (B u) u = 0 := by
      have hu_sq_zero : ‖u‖[f; x] ^ (2 : ℕ) = 0 := by simp [hu]
      have hu_inner_zero : inner ℝ u (hessian f x u) = 0 := by
        nlinarith [hu_sq, hu_sq_zero]
      rw [show (B u) u = inner ℝ (hessian f x u) u from hessianBilinAt_apply f x u u,
        real_inner_comm]
      exact hu_inner_zero
    have hu_ker : u ∈ LinearMap.ker B :=
      (LinearMap.BilinForm.apply_apply_same_eq_zero_iff B hB_nonneg hB_symm).1 hu_quad
    have hu_ker' : B u = 0 := by simpa [LinearMap.mem_ker] using hu_ker
    have hself_zero : inner ℝ (hessian f x u) (hessian f x u) = 0 := by
      simpa [B, hessianBilinAt_apply] using
        congrArg (fun L : E →ₗ[ℝ] ℝ => L (hessian f x u)) hu_ker'
    exact inner_self_eq_zero.mp hself_zero
  · intro hu
    have hu_sq :
        ‖u‖[f; x] ^ (2 : ℕ) = 0 := by
      rw [sq_hessianLocalNorm_eq_inner_of_nonneg (f := f) (x := x) (u := u)
        (hxPos.inner_nonneg_right u)]
      simp [hu]
    have hu_nonneg : 0 ≤ ‖u‖[f; x] := hessianLocalNorm_nonneg f x u
    nlinarith

/-- A zero Hessian local norm is equivalent to annihilating every
Hessian bilinear pairing at the base point. -/
private lemma hessian_localRadical_iff_annihilates_hessian
    {f : E → ℝ} {x u : E} (hxPos : (hessian f x).IsPositive) :
    ‖u‖[f; x] = 0 ↔ ∀ z : E, inner ℝ u (hessian f x z) = 0 := by
  constructor
  · intro hu z
    have hHu : hessian f x u = 0 :=
      (hessian_localRadical_iff_hessian_eq_zero (f := f) (x := x) (u := u) hxPos).1 hu
    have hsym : inner ℝ (hessian f x u) z = inner ℝ u (hessian f x z) := by
      exact hxPos.isSymmetric u z
    simpa [hHu] using hsym.symm
  · intro hu
    have huu : inner ℝ u (hessian f x u) = 0 := hu u
    have hu_sq :
        ‖u‖[f; x] ^ (2 : ℕ) = 0 := by
      rw [sq_hessianLocalNorm_eq_inner_of_nonneg (f := f) (x := x) (u := u)
        (hxPos.inner_nonneg_right u)]
      simp [huu]
    have hu_nonneg : 0 ≤ ‖u‖[f; x] := hessianLocalNorm_nonneg f x u
    nlinarith

/-- Adding a Hessian-radical direction only rescales the local norm by
the scalar on the transverse direction. -/
private lemma hessianLocalNorm_add_smul_of_localRadical
    {f : E → ℝ} {x u w : E} (hxPos : (hessian f x).IsPositive)
    (hu : ∀ z : E, inner ℝ u (hessian f x z) = 0) (t : ℝ) :
    ‖u + t • w‖[f; x] = |t| * ‖w‖[f; x] := by
  have hHu : hessian f x u = 0 :=
    (hessian_localRadical_iff_hessian_eq_zero (f := f) (x := x) (u := u) hxPos).1
      ((hessian_localRadical_iff_annihilates_hessian (f := f) (x := x) (u := u) hxPos).2 hu)
  have hquad :
      inner ℝ (u + t • w) (hessian f x (u + t • w)) =
        t ^ (2 : ℕ) * inner ℝ w (hessian f x w) := by
    calc
      inner ℝ (u + t • w) (hessian f x (u + t • w))
          = inner ℝ (u + t • w) (t • hessian f x w) := by simp [hHu, map_add]
      _ = inner ℝ u (t • hessian f x w) + inner ℝ (t • w) (t • hessian f x w) := by
            rw [inner_add_left]
      _ = t * inner ℝ u (hessian f x w) + t * (t * inner ℝ w (hessian f x w)) := by
            simp [real_inner_smul_left, inner_smul_right]
      _ = t ^ (2 : ℕ) * inner ℝ w (hessian f x w) := by
            simp [hu w, pow_two, mul_assoc]
  have hw_quad_nonneg : 0 ≤ inner ℝ w (hessian f x w) := hxPos.inner_nonneg_right w
  -- Expand both local norms and use the exact quadratic identity coming from the radical
  -- annihilation of the mixed terms.
  rw [hessianLocalNorm_def, hquad, hessianLocalNorm_def]
  rw [Real.sqrt_mul (sq_nonneg t)]
  simp [Real.sqrt_sq_eq_abs]

/-- The Hessian local norm scales by the absolute value of the scalar
once the pointwise Hessian is positive semidefinite. -/
private lemma hessianLocalNorm_smul_eq_abs_of_isPositive
    {f : E → ℝ} {x u : E} (hxPos : (hessian f x).IsPositive) (a : ℝ) :
    ‖a • u‖[f; x] = |a| * ‖u‖[f; x] := by
  have hquad : 0 ≤ inner ℝ u (hessian f x u) := hxPos.inner_nonneg_right u
  -- Expand the scaled quadratic form before taking square roots.
  calc
    ‖a • u‖[f; x] = Real.sqrt ((a * a) * inner ℝ u (hessian f x u)) := by
      rw [hessianLocalNorm_def]
      congr 1
      simp [real_inner_smul_left, inner_smul_right, mul_assoc]
    _ = Real.sqrt (inner ℝ u (hessian f x u)) * Real.sqrt (a * a) := by
      rw [mul_comm, Real.sqrt_mul hquad]
    _ = |a| * ‖u‖[f; x] := by
      rw [show a * a = a ^ (2 : ℕ) by ring, Real.sqrt_sq_eq_abs, hessianLocalNorm_def]
      ring

/-- Subtracting the Hessian-bilinear projection of `d` onto `v`
produces a local-orthogonal residual and the corresponding Pythagorean identity. -/
private lemma hessianProjectionSplit
    {f : E → ℝ} {x d v : E} (hxPos : (hessian f x).IsPositive)
    (hv : ‖v‖[f; x] ≠ 0) :
    let α : ℝ := inner ℝ d (hessian f x v) / ‖v‖[f; x] ^ (2 : ℕ)
    let w : E := d - α • v
    inner ℝ w (hessian f x v) = 0 ∧
      ‖d‖[f; x] ^ (2 : ℕ) = ‖w‖[f; x] ^ (2 : ℕ) + (α * ‖v‖[f; x]) ^ (2 : ℕ) := by
  let α : ℝ := inner ℝ d (hessian f x v) / ‖v‖[f; x] ^ (2 : ℕ)
  let w : E := d - α • v
  have hv_sq_nonneg : 0 ≤ inner ℝ v (hessian f x v) := hxPos.inner_nonneg_right v
  have hv_sq :
      ‖v‖[f; x] ^ (2 : ℕ) = inner ℝ v (hessian f x v) :=
    sq_hessianLocalNorm_eq_inner_of_nonneg (f := f) (x := x) (u := v) hv_sq_nonneg
  have hv_sq_ne : ‖v‖[f; x] ^ (2 : ℕ) ≠ 0 := by
    exact pow_ne_zero 2 hv
  have hα :
      α * ‖v‖[f; x] ^ (2 : ℕ) = inner ℝ d (hessian f x v) := by
    dsimp [α]
    field_simp [hv_sq_ne]
  have horth :
      inner ℝ w (hessian f x v) = 0 := by
    -- The projection coefficient `α` is chosen to cancel the mixed Hessian pairing with `v`.
    calc
      inner ℝ w (hessian f x v)
          = inner ℝ d (hessian f x v) - α * inner ℝ v (hessian f x v) := by
              simp [w, inner_sub_left, real_inner_smul_left]
      _ = inner ℝ d (hessian f x v) - α * ‖v‖[f; x] ^ (2 : ℕ) := by
            rw [hv_sq]
      _ = 0 := by nlinarith [hα]
  have horth' :
      inner ℝ v (hessian f x w) = 0 := by
    -- Symmetry of the positive Hessian operator moves the orthogonality to the other slot.
    have hsym : inner ℝ v (hessian f x w) = inner ℝ w (hessian f x v) := by
      exact (hxPos.isSymmetric v w).symm.trans (real_inner_comm _ _)
    simpa [horth] using hsym
  have hw_sq_nonneg : 0 ≤ inner ℝ w (hessian f x w) := hxPos.inner_nonneg_right w
  have hw_sq :
      ‖w‖[f; x] ^ (2 : ℕ) = inner ℝ w (hessian f x w) :=
    sq_hessianLocalNorm_eq_inner_of_nonneg (f := f) (x := x) (u := w) hw_sq_nonneg
  have hd_sq_nonneg : 0 ≤ inner ℝ d (hessian f x d) := hxPos.inner_nonneg_right d
  have hd_sq :
      ‖d‖[f; x] ^ (2 : ℕ) = inner ℝ d (hessian f x d) :=
    sq_hessianLocalNorm_eq_inner_of_nonneg (f := f) (x := x) (u := d) hd_sq_nonneg
  have hd_eq : d = w + α • v := by
    -- Rewrite `d` back as the residual plus its Hessian projection onto `v`.
    dsimp [w]
    abel_nf
  have hpyth_inner :
      inner ℝ d (hessian f x d) =
        inner ℝ w (hessian f x w) + (α * ‖v‖[f; x]) ^ (2 : ℕ) := by
    -- Expand the Hessian quadratic form of the decomposition and cancel the mixed terms.
    calc
      inner ℝ d (hessian f x d)
          = inner ℝ (w + α • v) (hessian f x (w + α • v)) := by rw [hd_eq]
      _ = inner ℝ (w + α • v) (hessian f x w + α • hessian f x v) := by
            simp [map_add]
      _ = inner ℝ w (hessian f x w) + α * inner ℝ w (hessian f x v) +
            α * inner ℝ v (hessian f x w) + α * (α * inner ℝ v (hessian f x v)) := by
              simp [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right]
              ring
      _ = inner ℝ w (hessian f x w) + α * (α * inner ℝ v (hessian f x v)) := by
            simp [horth, horth']
      _ = inner ℝ w (hessian f x w) + α ^ (2 : ℕ) * ‖v‖[f; x] ^ (2 : ℕ) := by
            rw [hv_sq]
            ring
      _ = inner ℝ w (hessian f x w) + (α * ‖v‖[f; x]) ^ (2 : ℕ) := by ring
  constructor
  · exact horth
  · rw [hd_sq, hw_sq]
    exact hpyth_inner

/-- A local-orthonormal pair for the Hessian quadratic form models
the local norm by the Euclidean norm of the coefficients. -/
private lemma hessianLocalNorm_sq_of_localOrthonormalPair
    {f : E → ℝ} {x e₁ e₂ : E} (hxPos : (hessian f x).IsPositive)
    (he₁ : ‖e₁‖[f; x] = 1) (he₂ : ‖e₂‖[f; x] = 1)
    (horth : inner ℝ e₁ (hessian f x e₂) = 0) :
    ∀ a b : ℝ, ‖a • e₁ + b • e₂‖[f; x] ^ (2 : ℕ) = a ^ (2 : ℕ) + b ^ (2 : ℕ) := by
  have he₁_sq_nonneg : 0 ≤ inner ℝ e₁ (hessian f x e₁) := hxPos.inner_nonneg_right e₁
  have he₂_sq_nonneg : 0 ≤ inner ℝ e₂ (hessian f x e₂) := hxPos.inner_nonneg_right e₂
  have he₁_sq : inner ℝ e₁ (hessian f x e₁) = 1 := by
    simpa [he₁] using
      (sq_hessianLocalNorm_eq_inner_of_nonneg
        (f := f) (x := x) (u := e₁) he₁_sq_nonneg).symm
  have he₂_sq : inner ℝ e₂ (hessian f x e₂) = 1 := by
    simpa [he₂] using
      (sq_hessianLocalNorm_eq_inner_of_nonneg
        (f := f) (x := x) (u := e₂) he₂_sq_nonneg).symm
  have horth' : inner ℝ e₂ (hessian f x e₁) = 0 := by
    -- Symmetry moves the orthogonality relation to the opposite Hessian slot.
    have hsym : inner ℝ e₂ (hessian f x e₁) = inner ℝ e₁ (hessian f x e₂) := by
      exact (hxPos.isSymmetric e₂ e₁).symm.trans (real_inner_comm _ _)
    simpa [horth] using hsym
  intro a b
  have hab_nonneg : 0 ≤ inner ℝ (a • e₁ + b • e₂) (hessian f x (a • e₁ + b • e₂)) :=
    hxPos.inner_nonneg_right (a • e₁ + b • e₂)
  -- Expand the Hessian quadratic form in the local-orthonormal basis and cancel the cross terms.
  rw [sq_hessianLocalNorm_eq_inner_of_nonneg (f := f) (x := x) (u := a • e₁ + b • e₂) hab_nonneg]
  simp [map_add, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right, horth,
    horth', he₁_sq, he₂_sq, pow_two]

/-- A trilinear map is additive in its first slot. -/
private lemma trilinearApplyAddFirst
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (a₁ a₂ b c : E) :
    T ![a₁ + a₂, b, c] = T ![a₁, b, c] + T ![a₂, b, c] := by
  -- Rewrite the first-slot addition through the `Fin 3` `cons` API.
  simpa using T.cons_add ![b, c] a₁ a₂

/-- A trilinear map is additive in its second slot. -/
private lemma trilinearApplyAddSecond
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (a b₁ b₂ c : E) :
    T ![a, b₁ + b₂, c] = T ![a, b₁, c] + T ![a, b₂, c] := by
  -- Curry once so that the second slot becomes the first slot of a bilinear map.
  simpa using (T.curryLeft a).cons_add ![c] b₁ b₂

/-- A trilinear map is additive in its third slot. -/
private lemma trilinearApplyAddThird
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (a b c₁ c₂ : E) :
    T ![a, b, c₁ + c₂] = T ![a, b, c₁] + T ![a, b, c₂] := by
  -- Curry on the right so the last slot is an ordinary linear map.
  simpa using (T.curryRight ![a, b]).map_add c₁ c₂

/-- A trilinear map is homogeneous in its first slot. -/
private lemma trilinearApplySmulFirst
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (t : ℝ) (a b c : E) :
    T ![t • a, b, c] = t * T ![a, b, c] := by
  -- Rewrite the first-slot scaling through the `Fin 3` `cons` API.
  simpa [smul_eq_mul] using T.cons_smul ![b, c] t a

/-- A trilinear map is homogeneous in its second slot. -/
private lemma trilinearApplySmulSecond
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (t : ℝ) (a b c : E) :
    T ![a, t • b, c] = t * T ![a, b, c] := by
  -- Curry once so the second slot becomes the first slot of a bilinear map.
  simpa [smul_eq_mul] using (T.curryLeft a).cons_smul ![c] t b

/-- A trilinear map is homogeneous in its third slot. -/
private lemma trilinearApplySmulThird
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (t : ℝ) (a b c : E) :
    T ![a, b, t • c] = t * T ![a, b, c] := by
  have hvec : Function.update ![a, b, c] 2 (t • c) = ![a, b, t • c] := by
    -- Normalize the third-slot update to a three-entry vector literal.
    ext i
    fin_cases i <;> rfl
  have hself : Function.update ![a, b, c] 2 c = ![a, b, c] := by
    -- The untouched third slot rewrites back to the original vector literal.
    ext i
    fin_cases i <;> rfl
  rw [← hvec, T.map_update_smul, hself]
  simp [smul_eq_mul]

/-- The centered second difference of a symmetric trilinear form
isolates its `(u,w,w)` coefficient. -/
private lemma symmetricTrilinear_centeredSecondDifference
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (hswap12 : ∀ a b c : E, T ![a, b, c] = T ![b, a, c])
    (hswap23 : ∀ a b c : E, T ![a, b, c] = T ![a, c, b])
    (u w : E) (t : ℝ) :
    T ![u + t • w, u + t • w, u + t • w] +
        T ![u - t • w, u - t • w, u - t • w] -
          2 * T ![u, u, u] =
      6 * t ^ (2 : ℕ) * T ![u, w, w] := by
  have hplus :
      T ![u + t • w, u + t • w, u + t • w]
        = T ![u, u, u] + t * T ![u, u, w] + t * T ![u, w, u] + t * (t * T ![u, w, w]) +
            (t * T ![w, u, u] + t * (t * T ![w, u, w]) + t * (t * T ![w, w, u]) +
              t * (t * (t * T ![w, w, w]))) := by
    -- Expand the three `u + t • w` slots one at a time so every monomial appears explicitly.
    rw [trilinearApplyAddFirst]
    rw [trilinearApplyAddSecond, trilinearApplyAddSecond]
    rw [trilinearApplyAddThird, trilinearApplyAddThird, trilinearApplyAddThird,
      trilinearApplyAddThird]
    rw [trilinearApplySmulThird, trilinearApplySmulThird, trilinearApplySmulThird,
      trilinearApplySmulThird]
    rw [trilinearApplySmulSecond, trilinearApplySmulSecond,
      trilinearApplySmulSecond, trilinearApplySmulSecond,
      trilinearApplySmulFirst, trilinearApplySmulFirst,
      trilinearApplySmulFirst, trilinearApplySmulFirst]
    ring
  have hminus :
      T ![u - t • w, u - t • w, u - t • w]
        = T ![u, u, u] + (-t) * T ![u, u, w] + (-t) * T ![u, w, u] +
            (-t) * ((-t) * T ![u, w, w]) +
            ((-t) * T ![w, u, u] + (-t) * ((-t) * T ![w, u, w]) +
              (-t) * ((-t) * T ![w, w, u]) + (-t) * ((-t) * ((-t) * T ![w, w, w]))) := by
    -- Rewrite `u - t • w` as `u + (-t) • w` and repeat the same slotwise expansion.
    rw [show u - t • w = u + (-t) • w by simp [sub_eq_add_neg]]
    rw [trilinearApplyAddFirst]
    rw [trilinearApplyAddSecond, trilinearApplyAddSecond]
    rw [trilinearApplyAddThird, trilinearApplyAddThird, trilinearApplyAddThird,
      trilinearApplyAddThird]
    rw [trilinearApplySmulThird, trilinearApplySmulThird, trilinearApplySmulThird,
      trilinearApplySmulThird]
    rw [trilinearApplySmulSecond, trilinearApplySmulSecond,
      trilinearApplySmulSecond, trilinearApplySmulSecond,
      trilinearApplySmulFirst, trilinearApplySmulFirst,
      trilinearApplySmulFirst, trilinearApplySmulFirst]
    ring
  rw [hplus, hminus]
  -- Collapse the three two-`w` monomials to the common symmetric representative `T[u,w,w]`.
  rw [hswap23 u w u, hswap12 w u u, hswap23 u w u, hswap12 w u w, hswap23 w w u,
    hswap12 w u w]
  ring

/-- The third iterated derivative vanishes in the `(u,w,w)` slot
pattern when `u` lies in the Hessian local radical. -/
private lemma iteratedFDeriv_vanishes_on_hessian_localRadical
    {Mf : NNReal} {f : E → ℝ} {x u w : E}
    (hcontAt : ContDiffAt ℝ 3 f x)
    (hxPos : (hessian f x).IsPositive)
    (hdiag_x : ∀ z : E,
      |ReasLib.thirdDirectionalFDeriv f x z| ≤
        2 * (Mf : ℝ) * ‖z‖[f; x] ^ (3 : ℕ))
    (hu : ∀ z : E, inner ℝ u (hessian f x z) = 0) :
    iteratedFDeriv ℝ 3 f x ![u, w, w] = 0 := by
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ := iteratedFDeriv ℝ 3 f x
  have huNorm : ‖u‖[f; x] = 0 :=
    (hessian_localRadical_iff_annihilates_hessian (f := f) (x := x) (u := u) hxPos).2 hu
  have huConst : (fun _ : Fin 3 ↦ u) = ![u, u, u] := by
    ext i
    fin_cases i <;> rfl
  have huuu : T ![u, u, u] = 0 := by
    have hdiag_u : |T ![u, u, u]| ≤ 0 := by
      -- The diagonal cubic bound collapses to zero because `u` has zero Hessian local norm.
      simpa [T, ReasLib.thirdDirectionalFDeriv, huConst, huNorm] using
        hdiag_x u
    exact abs_eq_zero.mp (le_antisymm hdiag_u (abs_nonneg _))
  have hswap12 :
      ∀ a b c : E, T ![a, b, c] = T ![b, a, c] := by
    intro a b c
    simpa [T] using
      iteratedFDeriv_three_swap12_at
        (f := f) (x := x) (u₁ := a) (u₂ := b) (u₃ := c) hcontAt
  have hswap23 :
      ∀ a b c : E, T ![a, b, c] = T ![a, c, b] := by
    intro a b c
    simpa [T] using
      iteratedFDeriv_three_swap23_at
        (f := f) (x := x) (u₁ := a) (u₂ := b) (u₃ := c) hcontAt
  have hplusDiag (t : ℝ) :
      |T ![u + t • w, u + t • w, u + t • w]| ≤
        2 * (Mf : ℝ) * (|t| * ‖w‖[f; x]) ^ (3 : ℕ) := by
    have hconst : (fun _ : Fin 3 ↦ u + t • w) = ![u + t • w, u + t • w, u + t • w] := by
      ext i
      fin_cases i <;> rfl
    have hnorm :
        ‖u + t • w‖[f; x] = |t| * ‖w‖[f; x] :=
      hessianLocalNorm_add_smul_of_localRadical
        (f := f) (x := x) (u := u) (w := w) hxPos hu t
    -- Rewrite the diagonal bound on the translated direction back to
    -- `iteratedFDeriv`.
    simpa [T, ReasLib.thirdDirectionalFDeriv, hconst, hnorm] using
      hdiag_x (u + t • w)
  have hminusDiag (t : ℝ) :
      |T ![u - t • w, u - t • w, u - t • w]| ≤
        2 * (Mf : ℝ) * (|t| * ‖w‖[f; x]) ^ (3 : ℕ) := by
    have hconst : (fun _ : Fin 3 ↦ u - t • w) = ![u - t • w, u - t • w, u - t • w] := by
      ext i
      fin_cases i <;> rfl
    have hnorm :
        ‖u - t • w‖[f; x] = |t| * ‖w‖[f; x] := by
      calc
        ‖u - t • w‖[f; x] = ‖u + (-t) • w‖[f; x] := by simp [sub_eq_add_neg]
        _ = |-t| * ‖w‖[f; x] :=
          hessianLocalNorm_add_smul_of_localRadical
            (f := f) (x := x) (u := u) (w := w) hxPos hu (-t)
        _ = |t| * ‖w‖[f; x] := by simp
    -- The same local-radical norm collapse applies to the reflected direction `u - t • w`.
    simpa [T, ReasLib.thirdDirectionalFDeriv, hconst, hnorm] using
      hdiag_x (u - t • w)
  have hcoeffBound (t : ℝ) :
      |6 * t ^ (2 : ℕ) * T ![u, w, w]| ≤
        4 * (Mf : ℝ) * (|t| * ‖w‖[f; x]) ^ (3 : ℕ) := by
    have hcenter :
        T ![u + t • w, u + t • w, u + t • w] +
            T ![u - t • w, u - t • w, u - t • w] =
          6 * t ^ (2 : ℕ) * T ![u, w, w] := by
      simpa [huuu] using
        symmetricTrilinear_centeredSecondDifference T hswap12 hswap23 u w t
    rw [← hcenter]
    calc
      |T ![u + t • w, u + t • w, u + t • w] +
          T ![u - t • w, u - t • w, u - t • w]|
          ≤ |T ![u + t • w, u + t • w, u + t • w]| +
              |T ![u - t • w, u - t • w, u - t • w]| := abs_add_le _ _
      _ ≤ 2 * (Mf : ℝ) * (|t| * ‖w‖[f; x]) ^ (3 : ℕ) +
            2 * (Mf : ℝ) * (|t| * ‖w‖[f; x]) ^ (3 : ℕ) := by
          gcongr
          · exact hplusDiag t
          · exact hminusDiag t
      _ = 4 * (Mf : ℝ) * (|t| * ‖w‖[f; x]) ^ (3 : ℕ) := by ring
  have hsmall (t : ℝ) (ht : 0 < t) :
      |T ![u, w, w]| ≤ ((2 * (Mf : ℝ) * ‖w‖[f; x] ^ (3 : ℕ)) / 3) * t := by
    have hnorm_nonneg : 0 ≤ ‖w‖[f; x] := hessianLocalNorm_nonneg f x w
    have hcoeff := hcoeffBound t
    have hcoeff' :
        6 * t ^ (2 : ℕ) * |T ![u, w, w]| ≤
          4 * (Mf : ℝ) * t ^ (3 : ℕ) * ‖w‖[f; x] ^ (3 : ℕ) := by
      have hleft :
          |6 * t ^ (2 : ℕ) * T ![u, w, w]| =
            6 * t ^ (2 : ℕ) * |T ![u, w, w]| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (6 : ℝ) by norm_num),
          abs_of_nonneg (pow_two_nonneg t)]
      have hright :
          4 * (Mf : ℝ) * (|t| * ‖w‖[f; x]) ^ (3 : ℕ) =
            4 * (Mf : ℝ) * t ^ (3 : ℕ) * ‖w‖[f; x] ^ (3 : ℕ) := by
        rw [abs_of_pos ht]
        ring
      rwa [hleft, hright] at hcoeff
    have ht_sq_pos : 0 < t ^ (2 : ℕ) := by positivity
    have hfactored :
        t ^ (2 : ℕ) * (6 * |T ![u, w, w]|) ≤
          t ^ (2 : ℕ) * (4 * (Mf : ℝ) * t * ‖w‖[f; x] ^ (3 : ℕ)) := by
      convert hcoeff' using 1 <;> ring
    have hlinear :
        6 * |T ![u, w, w]| ≤ 4 * (Mf : ℝ) * t * ‖w‖[f; x] ^ (3 : ℕ) :=
      le_of_mul_le_mul_left hfactored ht_sq_pos
    nlinarith
  by_cases hzero : T ![u, w, w] = 0
  · simpa [T] using hzero
  have habs_pos : 0 < |T ![u, w, w]| := abs_pos.mpr hzero
  let K : ℝ := ((2 * (Mf : ℝ) * ‖w‖[f; x] ^ (3 : ℕ)) / 3)
  have hK_nonneg : 0 ≤ K := by
    have hMf_nonneg : 0 ≤ (Mf : ℝ) := by exact_mod_cast Mf.2
    have hw_nonneg : 0 ≤ ‖w‖[f; x] := hessianLocalNorm_nonneg f x w
    have hw_pow_nonneg : 0 ≤ ‖w‖[f; x] ^ (3 : ℕ) := pow_nonneg hw_nonneg _
    dsimp [K]
    nlinarith
  have hK_pos : 0 < K + 1 := by
    nlinarith
  let t0 : ℝ := |T ![u, w, w]| / (K + 1)
  have ht0_pos : 0 < t0 := by
    -- Choose an explicit positive step where the linear bound forces a contradiction.
    dsimp [t0]
    exact div_pos habs_pos hK_pos
  have hbound0 := hsmall t0 ht0_pos
  have hbound0' : |T ![u, w, w]| ≤ K * (|T ![u, w, w]| / (K + 1)) := by
    simpa [K, t0] using hbound0
  have hmul :
      (K + 1) * |T ![u, w, w]| ≤ K * |T ![u, w, w]| := by
    have hmul0 := mul_le_mul_of_nonneg_left hbound0' hK_pos.le
    have hrhs : (K + 1) * (K * (|T ![u, w, w]| / (K + 1))) = K * |T ![u, w, w]| := by
      field_simp [hK_pos.ne']
    rwa [hrhs] at hmul0
  nlinarith

/-- If a Hessian-radical direction occupies the first slot, then the
entire symmetric third derivative vanishes. -/
private lemma iteratedFDeriv_firstSlot_zero_of_hessian_localRadical
    {Mf : NNReal} {f : E → ℝ} {x u v w : E}
    (hcontAt : ContDiffAt ℝ 3 f x)
    (hxPos : (hessian f x).IsPositive)
    (hdiag_x : ∀ z : E,
      |ReasLib.thirdDirectionalFDeriv f x z| ≤
        2 * (Mf : ℝ) * ‖z‖[f; x] ^ (3 : ℕ))
    (hu : ∀ z : E, inner ℝ u (hessian f x z) = 0) :
    iteratedFDeriv ℝ 3 f x ![u, v, w] = 0 := by
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ := iteratedFDeriv ℝ 3 f x
  have hvv : T ![u, v, v] = 0 := by
    simpa [T] using
      iteratedFDeriv_vanishes_on_hessian_localRadical
        (Mf := Mf) (f := f) (x := x) (u := u) (w := v) hcontAt hxPos hdiag_x hu
  have hww : T ![u, w, w] = 0 := by
    simpa [T] using
      iteratedFDeriv_vanishes_on_hessian_localRadical
        (Mf := Mf) (f := f) (x := x) (u := u) (w := w) hcontAt hxPos hdiag_x hu
  have hsumZero : T ![u, v + w, v + w] = 0 := by
    simpa [T] using
      iteratedFDeriv_vanishes_on_hessian_localRadical
        (Mf := Mf) (f := f) (x := x) (u := u) (w := v + w) hcontAt hxPos hdiag_x hu
  have hsumExpand :
      T ![u, v + w, v + w] =
        T ![u, v, v] + T ![u, v, w] + T ![u, w, v] + T ![u, w, w] := by
    have hfirst :
        Function.update ![u, v, v + w] 1 (v + w) = ![u, v + w, v + w] := by
      ext i
      fin_cases i <;> rfl
    have hsecond :
        Function.update ![u, v, v] 2 (v + w) = ![u, v, v + w] := by
      ext i
      fin_cases i <;> rfl
    have hthird :
        Function.update ![u, w, v] 2 (v + w) = ![u, w, v + w] := by
      ext i
      fin_cases i <;> rfl
    have hfourth :
        Function.update ![u, v, v + w] 1 v = ![u, v, v + w] := by
      ext i
      fin_cases i <;> rfl
    have hfifth :
        Function.update ![u, v, v + w] 1 w = ![u, w, v + w] := by
      ext i
      fin_cases i <;> rfl
    have hsix : Function.update ![u, v, v] 2 v = ![u, v, v] := by
      ext i
      fin_cases i <;> rfl
    have hseven : Function.update ![u, v, v] 2 w = ![u, v, w] := by
      ext i
      fin_cases i <;> rfl
    have height : Function.update ![u, w, v] 2 v = ![u, w, v] := by
      ext i
      fin_cases i <;> rfl
    have hnine : Function.update ![u, w, v] 2 w = ![u, w, w] := by
      ext i
      fin_cases i <;> rfl
    -- Expand the second slot first and then the third slot in each summand.
    rw [← hfirst, T.map_update_add, hfourth, hfifth,
      ← hsecond, ← hthird, T.map_update_add, T.map_update_add]
    rw [hsix, hseven, height, hnine]
    simp [add_left_comm, add_comm]
  have hswap23 :
      T ![u, w, v] = T ![u, v, w] := by
    simpa [T] using
      (iteratedFDeriv_three_swap23_at
        (f := f) (x := x) (u₁ := u) (u₂ := w) (u₃ := v) hcontAt)
  -- The `v + w` diagonal expansion leaves only the two equal cross terms, so they must vanish.
  rw [hsumExpand, hvv, hww, hswap23, zero_add, add_zero] at hsumZero
  nlinarith

/-- If the repeated direction lies in the Hessian local radical, then
the `(d,v,v)` third-derivative slot pattern also vanishes after swapping the first two slots. -/
private lemma iteratedFDeriv_dvv_vanishes_on_hessian_localRadical
    {Mf : NNReal} {f : E → ℝ} {x d v : E}
    (hcontAt : ContDiffAt ℝ 3 f x)
    (hxPos : (hessian f x).IsPositive)
    (hdiag_x : ∀ z : E,
      |ReasLib.thirdDirectionalFDeriv f x z| ≤
        2 * (Mf : ℝ) * ‖z‖[f; x] ^ (3 : ℕ))
    (hv : ∀ z : E, inner ℝ v (hessian f x z) = 0) :
    iteratedFDeriv ℝ 3 f x ![d, v, v] = 0 := by
  -- Swap the Hessian-radical direction into the first slot, apply the stronger vanishing helper,
  -- and swap back only at the API level.
  calc
    iteratedFDeriv ℝ 3 f x ![d, v, v]
        = iteratedFDeriv ℝ 3 f x ![v, d, v] := by
            simpa using
              (iteratedFDeriv_three_swap12_at
                (f := f) (x := x) (u₁ := d) (u₂ := v) (u₃ := v) hcontAt)
    _ = 0 := by
          exact
            iteratedFDeriv_firstSlot_zero_of_hessian_localRadical
              (Mf := Mf) (f := f) (x := x) (u := v) (v := d) (w := v)
              hcontAt hxPos hdiag_x hv

/-- Dividing a nonzero coefficient pair by its Euclidean radius
produces a unit-circle pair and factors that radius back out of the vector combination. -/
private lemma normModel2D_normalizeCoeffs
    {e₁ e₂ : E} {a b r : ℝ}
    (hr : r = Real.sqrt (a ^ (2 : ℕ) + b ^ (2 : ℕ))) (hr_ne : r ≠ 0) :
    a • e₁ + b • e₂ = r • ((a / r) • e₁ + (b / r) • e₂) ∧
      (a / r) ^ (2 : ℕ) + (b / r) ^ (2 : ℕ) = 1 := by
  constructor
  · -- Factor the common Euclidean radius out of the two coefficients.
    have ha : r * (a / r) = a := by
      field_simp [hr_ne]
    have hb : r * (b / r) = b := by
      field_simp [hr_ne]
    calc
      a • e₁ + b • e₂ = (r * (a / r)) • e₁ + (r * (b / r)) • e₂ := by rw [ha, hb]
      _ = r • ((a / r) • e₁) + r • ((b / r) • e₂) := by simp [smul_smul]
      _ = r • ((a / r) • e₁ + (b / r) • e₂) := by rw [smul_add]
  · -- Dividing by the Euclidean radius puts the coefficient pair on the unit circle.
    have hsq : r ^ (2 : ℕ) = a ^ (2 : ℕ) + b ^ (2 : ℕ) := by
      rw [hr]
      exact Real.sq_sqrt (by positivity)
    rw [pow_two, pow_two]
    field_simp [hr_ne]
    nlinarith [hsq]

/-- On a two-dimensional Hessian-orthonormal model, a unit-circle sample has diagonal
value bounded in absolute value by twice the self-concordance constant. -/
private lemma unitCircleDiagonalSampleBound
    {x e₁ e₂ : E}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (Mf : NNReal) (f : E → ℝ)
    (hnorm_model :
      ∀ a b : ℝ, ‖a • e₁ + b • e₂‖[f; x] ^ (2 : ℕ) = a ^ (2 : ℕ) + b ^ (2 : ℕ))
    (hdiag :
      ∀ z : E, |T ![z, z, z]| ≤ 2 * (Mf : ℝ) * ‖z‖[f; x] ^ (3 : ℕ)) :
    ∀ c s : ℝ, c ^ (2 : ℕ) + s ^ (2 : ℕ) = 1 →
      |T ![c • e₁ + s • e₂, c • e₁ + s • e₂, c • e₁ + s • e₂]| ≤ 2 * (Mf : ℝ) := by
  intro c s hunit
  have hnorm_sq : ‖c • e₁ + s • e₂‖[f; x] ^ (2 : ℕ) = 1 := by
    rw [hnorm_model, hunit]
  have hnorm_nonneg : 0 ≤ ‖c • e₁ + s • e₂‖[f; x] :=
    hessianLocalNorm_nonneg f x (c • e₁ + s • e₂)
  have hnorm_eq : ‖c • e₁ + s • e₂‖[f; x] = 1 := by
    nlinarith
  -- Specialize the diagonal cubic bound to a unit vector in the normalized 2D model.
  simpa [hnorm_eq] using hdiag (c • e₁ + s • e₂)

/-- The diagonal value of a symmetric trilinear map on
`a • e₁ + b • e₂` expands into the four basis monomials. -/
private lemma symmetricTrilinear_diagonalOnTwoVectors
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (hswap12 : ∀ a b c : E, T ![a, b, c] = T ![b, a, c])
    (hswap23 : ∀ a b c : E, T ![a, b, c] = T ![a, c, b])
    (e₁ e₂ : E) (a b : ℝ) :
    T ![a • e₁ + b • e₂, a • e₁ + b • e₂, a • e₁ + b • e₂] =
      a ^ (3 : ℕ) * T ![e₁, e₁, e₁] +
        3 * a ^ (2 : ℕ) * b * T ![e₁, e₁, e₂] +
          3 * a * b ^ (2 : ℕ) * T ![e₁, e₂, e₂] +
            b ^ (3 : ℕ) * T ![e₂, e₂, e₂] := by
  -- Expand the three identical slots once and normalize the mixed monomials via symmetry.
  rw [trilinearApplyAddFirst]
  rw [trilinearApplyAddSecond, trilinearApplyAddSecond]
  rw [trilinearApplyAddThird, trilinearApplyAddThird, trilinearApplyAddThird,
    trilinearApplyAddThird]
  rw [trilinearApplySmulThird, trilinearApplySmulThird, trilinearApplySmulThird,
    trilinearApplySmulThird]
  rw [trilinearApplySmulSecond, trilinearApplySmulSecond, trilinearApplySmulSecond,
    trilinearApplySmulSecond]
  rw [trilinearApplySmulFirst, trilinearApplySmulFirst, trilinearApplySmulFirst,
    trilinearApplySmulFirst, trilinearApplySmulFirst, trilinearApplySmulFirst,
    trilinearApplySmulFirst,
    trilinearApplySmulFirst]
  rw [trilinearApplySmulThird, trilinearApplySmulThird, trilinearApplySmulThird,
    trilinearApplySmulThird]
  rw [trilinearApplySmulSecond, trilinearApplySmulSecond, trilinearApplySmulSecond,
    trilinearApplySmulSecond]
  rw [hswap23 e₁ e₂ e₁, hswap12 e₂ e₁ e₁, hswap23 e₁ e₂ e₁, hswap12 e₂ e₁ e₂,
    hswap23 e₂ e₂ e₁, hswap12 e₂ e₁ e₂]
  ring

/-- A first-quadrant unit-circle coefficient pair lifts to the
cubic-angle parameters used by the three-sample interpolation identity. -/
private lemma firstQuadrantUnitCircle_hasThirdAngleParameters
    {c s : ℝ} (hc_nonneg : 0 ≤ c) (hs_nonneg : 0 ≤ s)
    (hunit : c ^ (2 : ℕ) + s ^ (2 : ℕ) = 1) :
    ∃ sa ca : ℝ,
      sa ^ (2 : ℕ) + ca ^ (2 : ℕ) = 1 ∧
        s = 4 * ca ^ (3 : ℕ) - 3 * ca ∧
          c = 3 * sa - 4 * sa ^ (3 : ℕ) := by
  let θ : ℝ := Real.arcsin c / 3
  refine ⟨Real.sin θ, Real.cos θ, ?_, ?_, ?_⟩
  · -- The lifted pair still lies on the Euclidean unit circle.
    simpa [θ] using Real.sin_sq_add_cos_sq θ
  · -- The cosine triple-angle identity recovers the second coefficient `s`.
    have hc_lower : -1 ≤ c := by nlinarith
    have hc_upper : c ≤ 1 := by nlinarith [hunit]
    have hθ_three : Real.arcsin c = 3 * θ := by
      dsimp [θ]
      ring
    have hsqrt :
        Real.sqrt (1 - c ^ (2 : ℕ)) = s := by
      apply (Real.sqrt_eq_iff_eq_sq ?_ hs_nonneg).2
      · nlinarith [hunit]
      · nlinarith [hunit]
    calc
      s = Real.sqrt (1 - c ^ (2 : ℕ)) := by symm; exact hsqrt
      _ = Real.cos (Real.arcsin c) := by symm; exact Real.cos_arcsin c
      _ = Real.cos (3 * θ) := by rw [hθ_three]
      _ = 4 * Real.cos θ ^ (3 : ℕ) - 3 * Real.cos θ := by rw [Real.cos_three_mul]
  · -- The sine triple-angle identity recovers the first coefficient `c`.
    have hc_lower : -1 ≤ c := by nlinarith
    have hc_upper : c ≤ 1 := by nlinarith [hunit]
    have hθ_three : Real.arcsin c = 3 * θ := by
      dsimp [θ]
      ring
    calc
      c = Real.sin (Real.arcsin c) := by
            symm
            exact Real.sin_arcsin hc_lower hc_upper
      _ = Real.sin (3 * θ) := by rw [hθ_three]
      _ = 3 * Real.sin θ - 4 * Real.sin θ ^ (3 : ℕ) := by rw [Real.sin_three_mul]

/-- The mixed repeated-slot coefficient `T[c • e₁ + s • e₂, e₂, e₂]`
is an explicit convex combination of three diagonal unit-circle samples after a cubic-angle
reparameterization. -/
private lemma symmetricTrilinear_thirdAngleInterpolation
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (hswap12 : ∀ a b c : E, T ![a, b, c] = T ![b, a, c])
    (hswap23 : ∀ a b c : E, T ![a, b, c] = T ![a, c, b])
    {x e₁ e₂ : E} {sa ca c s : ℝ}
    (hsq : sa ^ (2 : ℕ) + ca ^ (2 : ℕ) = 1)
    (hs : s = 4 * ca ^ (3 : ℕ) - 3 * ca)
    (hc : c = 3 * sa - 4 * sa ^ (3 : ℕ)) :
    let l₀ : ℝ := (4 * sa ^ (2 : ℕ) - 3) ^ (2 : ℕ) / 9
    let l₁ : ℝ := (4 : ℝ) / 9 * sa ^ (2 : ℕ) * (sa + Real.sqrt 3 * ca) ^ (2 : ℕ)
    let l₂ : ℝ := (4 : ℝ) / 9 * sa ^ (2 : ℕ) * (sa - Real.sqrt 3 * ca) ^ (2 : ℕ)
    let v₀ : E := sa • e₁ + ca • e₂
    let v₁ : E :=
      (-sa / 2 + (Real.sqrt 3 / 2) * ca) • e₁ + (-ca / 2 - (Real.sqrt 3 / 2) * sa) • e₂
    let v₂ : E :=
      (-sa / 2 - (Real.sqrt 3 / 2) * ca) • e₁ + (-ca / 2 + (Real.sqrt 3 / 2) * sa) • e₂
    T ![c • e₁ + s • e₂, e₂, e₂] =
      l₀ * T ![v₀, v₀, v₀] + l₁ * T ![v₁, v₁, v₁] + l₂ * T ![v₂, v₂, v₂] := by
  -- Compare the coefficients of the four cubic monomials in the fixed basis.
  dsimp
  set l₀ : ℝ := (4 * sa ^ (2 : ℕ) - 3) ^ (2 : ℕ) / 9
  set l₁ : ℝ := (4 : ℝ) / 9 * sa ^ (2 : ℕ) * (sa + Real.sqrt 3 * ca) ^ (2 : ℕ)
  set l₂ : ℝ := (4 : ℝ) / 9 * sa ^ (2 : ℕ) * (sa - Real.sqrt 3 * ca) ^ (2 : ℕ)
  set a₁ : ℝ := -sa / 2 + (Real.sqrt 3 / 2) * ca
  set b₁ : ℝ := -ca / 2 - (Real.sqrt 3 / 2) * sa
  set a₂ : ℝ := -sa / 2 - (Real.sqrt 3 / 2) * ca
  set b₂ : ℝ := -ca / 2 + (Real.sqrt 3 / 2) * sa
  set v₀ : E := sa • e₁ + ca • e₂
  set v₁ : E := a₁ • e₁ + b₁ • e₂
  set v₂ : E := a₂ • e₁ + b₂ • e₂
  set A : ℝ := T ![e₁, e₁, e₁]
  set B : ℝ := T ![e₁, e₁, e₂]
  set C : ℝ := T ![e₁, e₂, e₂]
  set D : ℝ := T ![e₂, e₂, e₂]
  have hsqrt_sq : (Real.sqrt 3) ^ (2 : ℕ) = 3 := by
    rw [show (Real.sqrt 3) ^ (2 : ℕ) = (Real.sqrt 3) ^ 2 by rfl]
    rw [Real.sq_sqrt (by positivity)]
  have hsq' : sa * sa + ca * ca = 1 := by
    simpa [pow_two] using hsq
  have hsqrt_sq' : Real.sqrt 3 * Real.sqrt 3 = 3 := by
    simpa [pow_two] using hsqrt_sq
  have hca2 : ca ^ (2 : ℕ) = 1 - sa ^ (2 : ℕ) := by
    nlinarith [hsq]
  have hca3 : ca ^ (3 : ℕ) = ca * (1 - sa ^ (2 : ℕ)) := by
    rw [show ca ^ (3 : ℕ) = ca * ca ^ (2 : ℕ) by ring, hca2]
  have hca4 : ca ^ (4 : ℕ) = (1 - sa ^ (2 : ℕ)) ^ (2 : ℕ) := by
    rw [show ca ^ (4 : ℕ) = (ca ^ (2 : ℕ)) ^ (2 : ℕ) by ring, hca2]
  have hca5 : ca ^ (5 : ℕ) = ca * (1 - sa ^ (2 : ℕ)) ^ (2 : ℕ) := by
    rw [show ca ^ (5 : ℕ) = ca * ca ^ (4 : ℕ) by ring, hca4]
  have hsqrt_four : (Real.sqrt 3) ^ (4 : ℕ) = 9 := by
    calc
      (Real.sqrt 3) ^ (4 : ℕ) = ((Real.sqrt 3) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ = 9 := by rw [hsqrt_sq]; norm_num
  have hleft :
      T ![c • e₁ + s • e₂, e₂, e₂] = c * C + s * D := by
    -- The left side only uses the canonical basis monomials with two `e₂` slots.
    rw [trilinearApplyAddFirst, trilinearApplySmulFirst, trilinearApplySmulFirst]
  have hv₀ :
      T ![v₀, v₀, v₀] =
        sa ^ (3 : ℕ) * A +
          3 * sa ^ (2 : ℕ) * ca * B +
            3 * sa * ca ^ (2 : ℕ) * C +
              ca ^ (3 : ℕ) * D := by
    -- The first sample is the direct diagonal expansion of `(sa,ca)`.
    simpa [v₀, A, B, C, D] using
      symmetricTrilinear_diagonalOnTwoVectors T hswap12 hswap23 e₁ e₂ sa ca
  have hv₁ :
      T ![v₁, v₁, v₁] =
        a₁ ^ (3 : ℕ) * A +
          3 * a₁ ^ (2 : ℕ) * b₁ * B +
            3 * a₁ * b₁ ^ (2 : ℕ) * C +
              b₁ ^ (3 : ℕ) * D := by
    -- The second sample uses the same diagonal expansion at the rotated coefficients.
    simpa [v₁, a₁, b₁, A, B, C, D] using
      symmetricTrilinear_diagonalOnTwoVectors T hswap12 hswap23 e₁ e₂ a₁ b₁
  have hv₂ :
      T ![v₂, v₂, v₂] =
        a₂ ^ (3 : ℕ) * A +
          3 * a₂ ^ (2 : ℕ) * b₂ * B +
            3 * a₂ * b₂ ^ (2 : ℕ) * C +
              b₂ ^ (3 : ℕ) * D := by
    -- The third sample is the reflected rotated coefficient pair.
    simpa [v₂, a₂, b₂, A, B, C, D] using
      symmetricTrilinear_diagonalOnTwoVectors T hswap12 hswap23 e₁ e₂ a₂ b₂
  have hA :
      l₀ * sa ^ (3 : ℕ) + l₁ * a₁ ^ (3 : ℕ) + l₂ * a₂ ^ (3 : ℕ) = 0 := by
    -- The `T[e₁,e₁,e₁]` coefficient cancels from the three-sample combination.
    simp [l₀, l₁, l₂, a₁, a₂]
    ring_nf
    rw [hsqrt_four, hsqrt_sq, hca4, hca2]
    ring_nf
  have hB :
      l₀ * (3 * sa ^ (2 : ℕ) * ca) +
        l₁ * (3 * a₁ ^ (2 : ℕ) * b₁) +
          l₂ * (3 * a₂ ^ (2 : ℕ) * b₂) = 0 := by
    -- The `T[e₁,e₁,e₂]` coefficient cancels for the same reason.
    simp [l₀, l₁, l₂, a₁, b₁, a₂, b₂]
    ring_nf
    rw [hsqrt_four, hsqrt_sq, hca5, hca3]
    ring_nf
  have hC :
      l₀ * (3 * sa * ca ^ (2 : ℕ)) +
        l₁ * (3 * a₁ * b₁ ^ (2 : ℕ)) +
          l₂ * (3 * a₂ * b₂ ^ (2 : ℕ)) = c := by
    -- The surviving `T[e₁,e₂,e₂]` coefficient is exactly the cubic-angle sine expression.
    rw [hc]
    simp [l₀, l₁, l₂, a₁, b₁, a₂, b₂]
    ring_nf
    rw [hsqrt_four, hsqrt_sq, hca4, hca2]
    ring_nf
  have hD :
      l₀ * ca ^ (3 : ℕ) + l₁ * b₁ ^ (3 : ℕ) + l₂ * b₂ ^ (3 : ℕ) = s := by
    -- The surviving `T[e₂,e₂,e₂]` coefficient is exactly the cubic-angle cosine expression.
    rw [hs]
    simp [l₀, l₁, l₂, b₁, b₂]
    ring_nf
    rw [hsqrt_four, hsqrt_sq, hca5, hca3]
    ring_nf
  rw [hleft, hv₀, hv₁, hv₂]
  -- Regroup the diagonal expansions by the four canonical basis monomials and use the scalar
  -- coefficient identities proved above.
  have hcollect :
      l₀ * (sa ^ (3 : ℕ) * A + 3 * sa ^ (2 : ℕ) * ca * B + 3 * sa * ca ^ (2 : ℕ) * C +
          ca ^ (3 : ℕ) * D) +
        l₁ * (a₁ ^ (3 : ℕ) * A + 3 * a₁ ^ (2 : ℕ) * b₁ * B + 3 * a₁ * b₁ ^ (2 : ℕ) * C +
          b₁ ^ (3 : ℕ) * D) +
          l₂ * (a₂ ^ (3 : ℕ) * A + 3 * a₂ ^ (2 : ℕ) * b₂ * B +
            3 * a₂ * b₂ ^ (2 : ℕ) * C + b₂ ^ (3 : ℕ) * D) =
        (l₀ * sa ^ (3 : ℕ) + l₁ * a₁ ^ (3 : ℕ) + l₂ * a₂ ^ (3 : ℕ)) * A +
          (l₀ * (3 * sa ^ (2 : ℕ) * ca) + l₁ * (3 * a₁ ^ (2 : ℕ) * b₁) +
            l₂ * (3 * a₂ ^ (2 : ℕ) * b₂)) * B +
              (l₀ * (3 * sa * ca ^ (2 : ℕ)) + l₁ * (3 * a₁ * b₁ ^ (2 : ℕ)) +
                l₂ * (3 * a₂ * b₂ ^ (2 : ℕ))) * C +
                  (l₀ * ca ^ (3 : ℕ) + l₁ * b₁ ^ (3 : ℕ) + l₂ * b₂ ^ (3 : ℕ)) * D := by
    ring
  rw [hcollect, hA, hB, hC, hD]
  ring

/-- In the first-quadrant unit-circle case, the mixed repeated-slot
term is bounded by the diagonal cubic bound through the three-sample interpolation formula. -/
private lemma symmetricTrilinear_unitCircle_dvvBound_onNormModel2D_nonneg
    {x e₁ e₂ : E}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (hswap12 : ∀ a b c : E, T ![a, b, c] = T ![b, a, c])
    (hswap23 : ∀ a b c : E, T ![a, b, c] = T ![a, c, b])
    (Mf : NNReal) (f : E → ℝ)
    (hnorm_model :
      ∀ a b : ℝ, ‖a • e₁ + b • e₂‖[f; x] ^ (2 : ℕ) = a ^ (2 : ℕ) + b ^ (2 : ℕ))
    (hdiag :
      ∀ z : E, |T ![z, z, z]| ≤ 2 * (Mf : ℝ) * ‖z‖[f; x] ^ (3 : ℕ))
    {c s : ℝ} (hc_nonneg : 0 ≤ c) (hs_nonneg : 0 ≤ s)
    (hunit : c ^ (2 : ℕ) + s ^ (2 : ℕ) = 1) :
    |T ![c • e₁ + s • e₂, e₂, e₂]| ≤ 2 * (Mf : ℝ) := by
  obtain ⟨sa, ca, hsq, hs, hc⟩ :=
    firstQuadrantUnitCircle_hasThirdAngleParameters hc_nonneg hs_nonneg hunit
  have hsqrt_sq : (Real.sqrt 3) ^ (2 : ℕ) = 3 := by
    rw [show (Real.sqrt 3) ^ (2 : ℕ) = (Real.sqrt 3) ^ 2 by rfl]
    rw [Real.sq_sqrt (by positivity)]
  have hsq' : sa * sa + ca * ca = 1 := by
    simpa [pow_two] using hsq
  have hca2 : ca ^ (2 : ℕ) = 1 - sa ^ (2 : ℕ) := by
    nlinarith [hsq]
  set l₀ : ℝ := (4 * sa ^ (2 : ℕ) - 3) ^ (2 : ℕ) / 9
  set l₁ : ℝ := (4 : ℝ) / 9 * sa ^ (2 : ℕ) * (sa + Real.sqrt 3 * ca) ^ (2 : ℕ)
  set l₂ : ℝ := (4 : ℝ) / 9 * sa ^ (2 : ℕ) * (sa - Real.sqrt 3 * ca) ^ (2 : ℕ)
  set a₁ : ℝ := -sa / 2 + (Real.sqrt 3 / 2) * ca
  set b₁ : ℝ := -ca / 2 - (Real.sqrt 3 / 2) * sa
  set a₂ : ℝ := -sa / 2 - (Real.sqrt 3 / 2) * ca
  set b₂ : ℝ := -ca / 2 + (Real.sqrt 3 / 2) * sa
  set v₀ : E := sa • e₁ + ca • e₂
  set v₁ : E := a₁ • e₁ + b₁ • e₂
  set v₂ : E := a₂ • e₁ + b₂ • e₂
  have hv₀_unit : sa ^ (2 : ℕ) + ca ^ (2 : ℕ) = 1 := hsq
  have hv₁_unit : a₁ ^ (2 : ℕ) + b₁ ^ (2 : ℕ) = 1 := by
    -- The second sample is a Euclidean rotation of `(sa,ca)`.
    simp [a₁, b₁]
    ring_nf
    rw [hsqrt_sq, hca2]
    ring_nf
  have hv₂_unit : a₂ ^ (2 : ℕ) + b₂ ^ (2 : ℕ) = 1 := by
    -- The third sample is the opposite Euclidean rotation of `(sa,ca)`.
    simp [a₂, b₂]
    ring_nf
    rw [hsqrt_sq, hca2]
    ring_nf
  have hbound₀ :
      |T ![v₀, v₀, v₀]| ≤ 2 * (Mf : ℝ) := by
    -- Each diagonal sample lies on the normalized unit circle, so the diagonal bound loses the
    -- norm factor.
    simpa [v₀] using unitCircleDiagonalSampleBound T Mf f hnorm_model hdiag sa ca hv₀_unit
  have hbound₁ :
      |T ![v₁, v₁, v₁]| ≤ 2 * (Mf : ℝ) := by
    simpa [v₁] using unitCircleDiagonalSampleBound T Mf f hnorm_model hdiag a₁ b₁ hv₁_unit
  have hbound₂ :
      |T ![v₂, v₂, v₂]| ≤ 2 * (Mf : ℝ) := by
    simpa [v₂] using unitCircleDiagonalSampleBound T Mf f hnorm_model hdiag a₂ b₂ hv₂_unit
  have hl₀_nonneg : 0 ≤ l₀ := by
    -- The interpolation weights are manifestly nonnegative squares.
    positivity
  have hl₁_nonneg : 0 ≤ l₁ := by
    positivity
  have hl₂_nonneg : 0 ≤ l₂ := by
    positivity
  have hweights :
      l₀ + l₁ + l₂ = 1 := by
    -- The three interpolation weights form a partition of unity.
    simp [l₀, l₁, l₂]
    ring_nf
    rw [hsqrt_sq, hca2]
    ring_nf
  have hinterp :=
    symmetricTrilinear_thirdAngleInterpolation T hswap12 hswap23
      (x := x) (e₁ := e₁) (e₂ := e₂) (sa := sa) (ca := ca) (c := c) (s := s) hsq hs hc
  have hinterp' :
      T ![c • e₁ + s • e₂, e₂, e₂] =
        l₀ * T ![v₀, v₀, v₀] + l₁ * T ![v₁, v₁, v₁] + l₂ * T ![v₂, v₂, v₂] := by
    simpa [l₀, l₁, l₂, v₀, v₁, v₂, a₁, b₁, a₂, b₂] using hinterp
  rw [hinterp']
  have habs₀ : |l₀ * T ![v₀, v₀, v₀]| = l₀ * |T ![v₀, v₀, v₀]| := by
    rw [abs_mul, abs_of_nonneg hl₀_nonneg]
  have habs₁ : |l₁ * T ![v₁, v₁, v₁]| = l₁ * |T ![v₁, v₁, v₁]| := by
    rw [abs_mul, abs_of_nonneg hl₁_nonneg]
  have habs₂ : |l₂ * T ![v₂, v₂, v₂]| = l₂ * |T ![v₂, v₂, v₂]| := by
    rw [abs_mul, abs_of_nonneg hl₂_nonneg]
  -- Apply the triangle inequality and then collapse the convex combination of the three sample
  -- bounds.
  have htri :
      |l₀ * T ![v₀, v₀, v₀] + l₁ * T ![v₁, v₁, v₁] + l₂ * T ![v₂, v₂, v₂]| ≤
        |l₀ * T ![v₀, v₀, v₀]| + |l₁ * T ![v₁, v₁, v₁]| + |l₂ * T ![v₂, v₂, v₂]| := by
    calc
      |l₀ * T ![v₀, v₀, v₀] + l₁ * T ![v₁, v₁, v₁] + l₂ * T ![v₂, v₂, v₂]|
          = |l₀ * T ![v₀, v₀, v₀] + (l₁ * T ![v₁, v₁, v₁] + l₂ * T ![v₂, v₂, v₂])| := by
              ring_nf
      _ ≤ |l₀ * T ![v₀, v₀, v₀]| + |l₁ * T ![v₁, v₁, v₁] + l₂ * T ![v₂, v₂, v₂]| :=
            abs_add_le _ _
      _ ≤ |l₀ * T ![v₀, v₀, v₀]| +
            (|l₁ * T ![v₁, v₁, v₁]| + |l₂ * T ![v₂, v₂, v₂]|) := by
              gcongr
              exact abs_add_le _ _
      _ = |l₀ * T ![v₀, v₀, v₀]| + |l₁ * T ![v₁, v₁, v₁]| + |l₂ * T ![v₂, v₂, v₂]| := by
            simp [add_assoc]
  calc
    |l₀ * T ![v₀, v₀, v₀] + l₁ * T ![v₁, v₁, v₁] + l₂ * T ![v₂, v₂, v₂]|
        ≤ |l₀ * T ![v₀, v₀, v₀]| + |l₁ * T ![v₁, v₁, v₁]| + |l₂ * T ![v₂, v₂, v₂]| :=
          htri
    _ = l₀ * |T ![v₀, v₀, v₀]| + l₁ * |T ![v₁, v₁, v₁]| + l₂ * |T ![v₂, v₂, v₂]| := by
          rw [habs₀, habs₁, habs₂]
    _ ≤ l₀ * (2 * (Mf : ℝ)) + l₁ * (2 * (Mf : ℝ)) + l₂ * (2 * (Mf : ℝ)) := by
          gcongr
    _ = (l₀ + l₁ + l₂) * (2 * (Mf : ℝ)) := by ring
    _ = 2 * (Mf : ℝ) := by rw [hweights]; ring

/-- The diagonal bound on a Hessian-orthonormal plane controls repeated-slot evaluations
at every unit-circle coefficient pair, with either sign in each coordinate. -/
private lemma symmetricTrilinear_unitCircle_dvvBound_onNormModel2D
    {x e₁ e₂ : E}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (hswap12 : ∀ a b c : E, T ![a, b, c] = T ![b, a, c])
    (hswap23 : ∀ a b c : E, T ![a, b, c] = T ![a, c, b])
    (Mf : NNReal) (f : E → ℝ)
    (hnorm_model :
      ∀ a b : ℝ, ‖a • e₁ + b • e₂‖[f; x] ^ (2 : ℕ) = a ^ (2 : ℕ) + b ^ (2 : ℕ))
    (hdiag :
      ∀ z : E, |T ![z, z, z]| ≤ 2 * (Mf : ℝ) * ‖z‖[f; x] ^ (3 : ℕ)) :
    ∀ c s : ℝ, c ^ (2 : ℕ) + s ^ (2 : ℕ) = 1 →
      |T ![c • e₁ + s • e₂, e₂, e₂]| ≤ 2 * (Mf : ℝ) := by
  intro c s hunit
  let σc : ℝ := if 0 ≤ c then 1 else -1
  let σs : ℝ := if 0 ≤ s then 1 else -1
  let e₁' : E := σc • e₁
  let e₂' : E := σs • e₂
  have hσc_sq : σc ^ (2 : ℕ) = 1 := by
    dsimp [σc]
    split_ifs <;> norm_num
  have hσs_sq : σs ^ (2 : ℕ) = 1 := by
    dsimp [σs]
    split_ifs <;> norm_num
  have hc_nonneg : 0 ≤ |c| := abs_nonneg c
  have hs_nonneg : 0 ≤ |s| := abs_nonneg s
  have hunit_abs : |c| ^ (2 : ℕ) + |s| ^ (2 : ℕ) = 1 := by
    simpa [pow_two] using hunit
  have hc_sign : c = σc * |c| := by
    dsimp [σc]
    split_ifs with hc
    · rw [abs_of_nonneg hc]
      ring
    · have hc_lt : c < 0 := lt_of_not_ge hc
      rw [abs_of_neg hc_lt]
      ring
  have hs_sign : s = σs * |s| := by
    dsimp [σs]
    split_ifs with hs
    · rw [abs_of_nonneg hs]
      ring
    · have hs_lt : s < 0 := lt_of_not_ge hs
      rw [abs_of_neg hs_lt]
      ring
  have hnorm_model' :
      ∀ a b : ℝ, ‖a • e₁' + b • e₂'‖[f; x] ^ (2 : ℕ) = a ^ (2 : ℕ) + b ^ (2 : ℕ) := by
    intro a b
    -- Flipping basis-vector signs preserves the same normalized 2D norm model.
    dsimp [e₁', e₂']
    calc
      ‖a • (σc • e₁) + b • (σs • e₂)‖[f; x] ^ (2 : ℕ)
          = ‖(a * σc) • e₁ + (b * σs) • e₂‖[f; x] ^ (2 : ℕ) := by
              simp [smul_smul]
      _ = (a * σc) ^ (2 : ℕ) + (b * σs) ^ (2 : ℕ) := hnorm_model (a * σc) (b * σs)
      _ = a ^ (2 : ℕ) + b ^ (2 : ℕ) := by
            rw [mul_pow, mul_pow, hσc_sq, hσs_sq, mul_one, mul_one]
  have hrew :
      T ![|c| • e₁' + |s| • e₂', e₂', e₂'] = T ![c • e₁ + s • e₂, e₂, e₂] := by
    -- The first slot is unchanged by the signed basis flip, and the repeated slots square away
    -- the sign on `e₂`.
    dsimp [e₁', e₂']
    rw [trilinearApplySmulSecond, trilinearApplySmulThird]
    have hfirst :
        |c| • (σc • e₁) + |s| • (σs • e₂) = c • e₁ + s • e₂ := by
      rw [smul_smul, smul_smul, mul_comm |c| σc, mul_comm |s| σs, ← hc_sign, ← hs_sign]
    rw [hfirst]
    calc
      σs * (σs * T ![c • e₁ + s • e₂, e₂, e₂])
          = (σs ^ (2 : ℕ)) * T ![c • e₁ + s • e₂, e₂, e₂] := by ring
      _ = T ![c • e₁ + s • e₂, e₂, e₂] := by rw [hσs_sq]; ring
  -- Flipping basis vectors reduces the unit-circle bound to the first quadrant.
  have hbound_abs :
      |T ![|c| • e₁' + |s| • e₂', e₂', e₂']| ≤ 2 * (Mf : ℝ) :=
    symmetricTrilinear_unitCircle_dvvBound_onNormModel2D_nonneg
      (T := T) (e₁ := e₁') (e₂ := e₂')
      hswap12 hswap23 (Mf := Mf) (f := f) hnorm_model' hdiag
      hc_nonneg hs_nonneg hunit_abs
  rw [← hrew]
  exact hbound_abs

/-- After normalizing the coefficients to the unit circle, the pure
2D unit-circle estimate immediately rescales back to arbitrary coefficients. -/
private lemma symmetricTrilinear_dvvBound_ofDiagonalBound_onNormModel2D
    {x e₁ e₂ : E}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (hswap12 : ∀ a b c : E, T ![a, b, c] = T ![b, a, c])
    (hswap23 : ∀ a b c : E, T ![a, b, c] = T ![a, c, b])
    (Mf : NNReal) (f : E → ℝ)
    (hnorm_model :
      ∀ a b : ℝ, ‖a • e₁ + b • e₂‖[f; x] ^ (2 : ℕ) = a ^ (2 : ℕ) + b ^ (2 : ℕ))
    (hdiag :
      ∀ z : E, |T ![z, z, z]| ≤ 2 * (Mf : ℝ) * ‖z‖[f; x] ^ (3 : ℕ)) :
    ∀ a b : ℝ,
      |T ![a • e₁ + b • e₂, e₂, e₂]| ≤
        2 * (Mf : ℝ) * Real.sqrt (a ^ (2 : ℕ) + b ^ (2 : ℕ)) := by
  intro a b
  let r : ℝ := Real.sqrt (a ^ (2 : ℕ) + b ^ (2 : ℕ))
  by_cases hr : r = 0
  · have hsq : r ^ (2 : ℕ) = 0 := by simpa [hr]
    have hab : a ^ (2 : ℕ) + b ^ (2 : ℕ) = 0 := by
      change (Real.sqrt (a ^ (2 : ℕ) + b ^ (2 : ℕ))) ^ (2 : ℕ) = 0 at hsq
      rw [Real.sq_sqrt (by positivity)] at hsq
      exact hsq
    have ha : a = 0 := by
      nlinarith [sq_nonneg a, sq_nonneg b, hab]
    have hb : b = 0 := by
      nlinarith [sq_nonneg a, sq_nonneg b, hab]
    have hzeroVec : T ![0, e₂, e₂] = 0 := by
      simpa using trilinearApplySmulFirst T 0 e₁ e₂ e₂
    -- In the zero-radius branch, both coefficients vanish and the bound is immediate.
    have hleft : |T ![a • e₁ + b • e₂, e₂, e₂]| = 0 := by
      rw [ha, hb]
      simp [hzeroVec]
    rw [hleft]
    simp [ha, hb]
  · obtain ⟨hvec, hunit⟩ :=
      normModel2D_normalizeCoeffs (e₁ := e₁) (e₂ := e₂) (a := a) (b := b) (r := r) rfl hr
    have hunitBound :
        |T ![(a / r) • e₁ + (b / r) • e₂, e₂, e₂]| ≤ 2 * (Mf : ℝ) :=
      symmetricTrilinear_unitCircle_dvvBound_onNormModel2D
        (T := T) (e₁ := e₁) (e₂ := e₂)
        hswap12 hswap23 (Mf := Mf) (f := f) hnorm_model hdiag
        (a / r) (b / r) hunit
    -- Pull the scalar `r` back out of the first slot and use that `r` is a square root.
    calc
      |T ![a • e₁ + b • e₂, e₂, e₂]|
          = |T ![r • ((a / r) • e₁ + (b / r) • e₂), e₂, e₂]| := by rw [hvec]
      _ = |r * T ![(a / r) • e₁ + (b / r) • e₂, e₂, e₂]| := by
            rw [trilinearApplySmulFirst]
      _ = |r| * |T ![(a / r) • e₁ + (b / r) • e₂, e₂, e₂]| := by rw [abs_mul]
      _ ≤ |r| * (2 * (Mf : ℝ)) := by
            gcongr
      _ = 2 * (Mf : ℝ) * Real.sqrt (a ^ (2 : ℕ) + b ^ (2 : ℕ)) := by
            rw [abs_of_nonneg (by
              dsimp [r]
              exact Real.sqrt_nonneg _)]
            dsimp [r]
            ring

/-- At a `C³` point with positive Hessian, a diagonal cubic bound with constant `2 M`
implies the sharp mixed bound `|D³f(x)[d,v,v]| ≤ 2 M ‖d‖[f; x] ‖v‖[f; x]²`,
including directions of zero Hessian local norm. -/
theorem abs_iteratedFDeriv_three_dvv_le
    {Mf : NNReal} {f : E → ℝ} {x : E}
    (hcontAt : ContDiffAt ℝ 3 f x)
    (hxPos : (hessian f x).IsPositive)
    (hdiag_x : ∀ z : E,
      |ReasLib.thirdDirectionalFDeriv f x z| ≤
        2 * (Mf : ℝ) * ‖z‖[f; x] ^ (3 : ℕ)) :
    ∀ d v : E,
      |iteratedFDeriv ℝ 3 f x ![d, v, v]| ≤
        2 * (Mf : ℝ) * ‖d‖[f; x] * ‖v‖[f; x] ^ (2 : ℕ) := by
  intro d v
  have hdiag_iter (z : E) :
      |iteratedFDeriv ℝ 3 f x ![z, z, z]| ≤ 2 * (Mf : ℝ) * ‖z‖[f; x] ^ (3 : ℕ) := by
    have hconst : (fun _ : Fin 3 ↦ z) = ![z, z, z] := by
      ext i
      fin_cases i <;> rfl
    simpa only [ReasLib.thirdDirectionalFDeriv, hconst] using hdiag_x z
  by_cases hd : ‖d‖[f; x] = 0
  · have hd_ann :
        ∀ z : E, inner ℝ d (hessian f x z) = 0 :=
      (hessian_localRadical_iff_annihilates_hessian (f := f) (x := x) (u := d) hxPos).1 hd
    have hzero :
        iteratedFDeriv ℝ 3 f x ![d, v, v] = 0 :=
      iteratedFDeriv_vanishes_on_hessian_localRadical
        (Mf := Mf) (f := f) (x := x) (u := d) (w := v) hcontAt hxPos
        hdiag_x
        hd_ann
    -- Once the first slot is radical, the mixed third derivative is zero and the target bound is
    -- immediate because the right-hand side also vanishes.
    simpa [hzero, hd]
  by_cases hv : ‖v‖[f; x] = 0
  · have hv_ann :
        ∀ z : E, inner ℝ v (hessian f x z) = 0 :=
      (hessian_localRadical_iff_annihilates_hessian (f := f) (x := x) (u := v) hxPos).1 hv
    have hzero :
        iteratedFDeriv ℝ 3 f x ![d, v, v] = 0 :=
      iteratedFDeriv_dvv_vanishes_on_hessian_localRadical
        (Mf := Mf) (f := f) (x := x) (d := d) (v := v) hcontAt hxPos
        hdiag_x
        hv_ann
    -- The repeated-slot radical case is the same after one symmetry swap.
    simpa [hzero, hv]
  have hd_pos : 0 < ‖d‖[f; x] :=
    lt_of_le_of_ne (hessianLocalNorm_nonneg f x d) (by
      intro hzero
      exact hd hzero.symm)
  have hv_pos : 0 < ‖v‖[f; x] :=
    lt_of_le_of_ne (hessianLocalNorm_nonneg f x v) (by
      intro hzero
      exact hv hzero.symm)
  have _hd_nonzero : ‖d‖[f; x] ≠ 0 := ne_of_gt hd_pos
  have _hv_nonzero : ‖v‖[f; x] ≠ 0 := ne_of_gt hv_pos
  let α : ℝ := inner ℝ d (hessian f x v) / ‖v‖[f; x] ^ (2 : ℕ)
  let w : E := d - α • v
  have hsplit :
      inner ℝ w (hessian f x v) = 0 ∧
        ‖d‖[f; x] ^ (2 : ℕ) = ‖w‖[f; x] ^ (2 : ℕ) + (α * ‖v‖[f; x]) ^ (2 : ℕ) := by
    simpa [α, w] using
      hessianProjectionSplit (f := f) (x := x) (d := d) (v := v) hxPos hv
  obtain ⟨horth, hpyth⟩ := hsplit
  have hd_eq : d = w + α • v := by
    -- Rewrite the original direction into the orthogonal residual plus the `v`-component.
    dsimp [w]
    abel_nf
  by_cases hw : ‖w‖[f; x] = 0
  · have hw_ann :
        ∀ z : E, inner ℝ w (hessian f x z) = 0 :=
      (hessian_localRadical_iff_annihilates_hessian (f := f) (x := x) (u := w) hxPos).1 hw
    have hw_zero :
        iteratedFDeriv ℝ 3 f x ![w, v, v] = 0 :=
      iteratedFDeriv_vanishes_on_hessian_localRadical
        (Mf := Mf) (f := f) (x := x) (u := w) (w := v) hcontAt hxPos
        hdiag_x
        hw_ann
    have hd_abs : ‖d‖[f; x] = |α| * ‖v‖[f; x] := by
      have hd_sq :
          ‖d‖[f; x] ^ (2 : ℕ) = (α * ‖v‖[f; x]) ^ (2 : ℕ) := by
        simpa [hw] using hpyth
      have hsqrt := congrArg Real.sqrt hd_sq
      simpa [Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (hessianLocalNorm_nonneg f x d),
        abs_of_nonneg (hessianLocalNorm_nonneg f x v)] using hsqrt
    -- Once the residual is radical, only the diagonal `v` contribution survives.
    calc
      |iteratedFDeriv ℝ 3 f x ![d, v, v]|
          = |iteratedFDeriv ℝ 3 f x ![w + α • v, v, v]| := by rw [hd_eq]
      _ = |iteratedFDeriv ℝ 3 f x ![w, v, v] + iteratedFDeriv ℝ 3 f x ![α • v, v, v]| := by
            rw [trilinearApplyAddFirst]
      _ = |α * iteratedFDeriv ℝ 3 f x ![v, v, v]| := by
            rw [hw_zero, trilinearApplySmulFirst]
            simp
      _ = |α| * |iteratedFDeriv ℝ 3 f x ![v, v, v]| := by rw [abs_mul]
      _ ≤ |α| * (2 * (Mf : ℝ) * ‖v‖[f; x] ^ (3 : ℕ)) := by
            gcongr
            exact hdiag_iter v
      _ = 2 * (Mf : ℝ) * (|α| * ‖v‖[f; x]) * ‖v‖[f; x] ^ (2 : ℕ) := by
            ring
      _ = 2 * (Mf : ℝ) * ‖d‖[f; x] * ‖v‖[f; x] ^ (2 : ℕ) := by
            rw [← hd_abs]
  have hw_pos : 0 < ‖w‖[f; x] :=
    lt_of_le_of_ne (hessianLocalNorm_nonneg f x w) (by
      intro hzero
      exact hw hzero.symm)
  let e₁ : E := (‖w‖[f; x])⁻¹ • w
  let e₂ : E := (‖v‖[f; x])⁻¹ • v
  have he₁_norm : ‖e₁‖[f; x] = 1 := by
    -- Normalize the nonradical residual direction.
    dsimp [e₁]
    rw [hessianLocalNorm_smul_eq_abs_of_isPositive (f := f) (x := x) (u := w) hxPos]
    simp [abs_of_pos (inv_pos.mpr hw_pos), hw_pos.ne']
  have he₂_norm : ‖e₂‖[f; x] = 1 := by
    -- Normalize the original repeated direction.
    dsimp [e₂]
    rw [hessianLocalNorm_smul_eq_abs_of_isPositive (f := f) (x := x) (u := v) hxPos]
    simp [abs_of_pos (inv_pos.mpr hv_pos), hv_pos.ne']
  have he₁e₂_orth : inner ℝ e₁ (hessian f x e₂) = 0 := by
    -- The normalized pair remains orthogonal for the Hessian bilinear form.
    simp [e₁, e₂, real_inner_smul_left, inner_smul_right, horth]
  have hnorm_model :
      ∀ a b : ℝ, ‖a • e₁ + b • e₂‖[f; x] ^ (2 : ℕ) = a ^ (2 : ℕ) + b ^ (2 : ℕ) :=
    hessianLocalNorm_sq_of_localOrthonormalPair
      (f := f) (x := x) (e₁ := e₁) (e₂ := e₂) hxPos he₁_norm he₂_norm he₁e₂_orth
  have hw_scale : ‖w‖[f; x] • e₁ = w := by
    -- Rescaling the normalized residual recovers the original residual vector.
    dsimp [e₁]
    rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
  have hv_scale : (α * ‖v‖[f; x]) • e₂ = α • v := by
    -- Rescaling the normalized repeated direction recovers its original `α`-multiple.
    dsimp [e₂]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hv_pos.ne', mul_one]
  have hd_model :
      d = ‖w‖[f; x] • e₁ + (α * ‖v‖[f; x]) • e₂ := by
    -- The orthogonal split is now expressed in the normalized local-orthonormal basis.
    calc
      d = w + α • v := hd_eq
      _ = ‖w‖[f; x] • e₁ + (α * ‖v‖[f; x]) • e₂ := by
            rw [hw_scale, hv_scale]
  have hv_scale' : ‖v‖[f; x] • e₂ = v := by
    -- Rescaling the normalized repeated direction recovers the original repeated vector.
    dsimp [e₂]
    rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ := iteratedFDeriv ℝ 3 f x
  have hswap12 :
      ∀ a b c : E, T ![a, b, c] = T ![b, a, c] := by
    intro a b c
    simpa [T] using
      iteratedFDeriv_three_swap12_at
        (f := f) (x := x) (u₁ := a) (u₂ := b) (u₃ := c) hcontAt
  have hswap23 :
      ∀ a b c : E, T ![a, b, c] = T ![a, c, b] := by
    intro a b c
    simpa [T] using
      iteratedFDeriv_three_swap23_at
        (f := f) (x := x) (u₁ := a) (u₂ := b) (u₃ := c) hcontAt
  have hdiag_model :
      ∀ z : E, |T ![z, z, z]| ≤ 2 * (Mf : ℝ) * ‖z‖[f; x] ^ (3 : ℕ) := by
    intro z
    simpa [T] using hdiag_iter z
  have hmodel_bound :
      |T ![‖w‖[f; x] • e₁ + (α * ‖v‖[f; x]) • e₂, e₂, e₂]| ≤
        2 * (Mf : ℝ) *
          Real.sqrt (‖w‖[f; x] ^ (2 : ℕ) + (α * ‖v‖[f; x]) ^ (2 : ℕ)) :=
    symmetricTrilinear_dvvBound_ofDiagonalBound_onNormModel2D
      (T := T) (e₁ := e₁) (e₂ := e₂)
      hswap12 hswap23 (Mf := Mf) (f := f) hnorm_model hdiag_model
      ‖w‖[f; x] (α * ‖v‖[f; x])
  have hroot :
      Real.sqrt (‖w‖[f; x] ^ (2 : ℕ) + (α * ‖v‖[f; x]) ^ (2 : ℕ)) = ‖d‖[f; x] := by
    -- The orthogonal decomposition identifies the Euclidean model radius with `‖d‖[f; x]`.
    have hsqrt := congrArg Real.sqrt hpyth.symm
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (hessianLocalNorm_nonneg f x d)] using hsqrt
  -- Rescale the unit-circle bound in the Hessian-orthonormal basis `(e₁, e₂)`.
  calc
    |iteratedFDeriv ℝ 3 f x ![d, v, v]| = |T ![d, v, v]| := by rfl
    _ = |T ![‖w‖[f; x] • e₁ + (α * ‖v‖[f; x]) • e₂, v, v]| := by rw [hd_model]
    _ = |T ![‖w‖[f; x] • e₁ + (α * ‖v‖[f; x]) • e₂, ‖v‖[f; x] • e₂, ‖v‖[f; x] • e₂]| := by
          have hslots :
              ![‖w‖[f; x] • e₁ + (α * ‖v‖[f; x]) • e₂, v, v] =
                ![‖w‖[f; x] • e₁ + (α * ‖v‖[f; x]) • e₂,
                  ‖v‖[f; x] • e₂, ‖v‖[f; x] • e₂] := by
            ext i
            fin_cases i <;> simp [hv_scale']
          rw [hslots]
    _ = |‖v‖[f; x] * (‖v‖[f; x] *
          T ![‖w‖[f; x] • e₁ + (α * ‖v‖[f; x]) • e₂, e₂, e₂])| := by
          rw [trilinearApplySmulSecond, trilinearApplySmulThird]
    _ = ‖v‖[f; x] ^ (2 : ℕ) *
          |T ![‖w‖[f; x] • e₁ + (α * ‖v‖[f; x]) • e₂, e₂, e₂]| := by
          simp [pow_two, abs_of_nonneg (hessianLocalNorm_nonneg f x v), mul_assoc, mul_comm]
    _ ≤ ‖v‖[f; x] ^ (2 : ℕ) *
          (2 * (Mf : ℝ) *
            Real.sqrt (‖w‖[f; x] ^ (2 : ℕ) + (α * ‖v‖[f; x]) ^ (2 : ℕ))) := by
          gcongr
    _ = 2 * (Mf : ℝ) *
          Real.sqrt (‖w‖[f; x] ^ (2 : ℕ) + (α * ‖v‖[f; x]) ^ (2 : ℕ)) *
            ‖v‖[f; x] ^ (2 : ℕ) := by
          ring
    _ = 2 * (Mf : ℝ) * ‖d‖[f; x] * ‖v‖[f; x] ^ (2 : ℕ) := by rw [hroot]

/-- At a `C³` point with positive Hessian, the diagonal cubic bound controls the absolute
quadratic form of the directional Hessian derivative by the Hessian quadratic form scaled
by twice the self-concordance constant times the direction’s local norm. -/
private lemma mixed_hessian_pairing_bound_of_third_deriv_bound
    {Mf : NNReal} {f : E → ℝ} {x : E}
    (hcontAt : ContDiffAt ℝ 3 f x)
    (hxPos : (hessian f x).IsPositive)
    (hdiag_x : ∀ u : E,
      |ReasLib.thirdDirectionalFDeriv f x u| ≤
        2 * (Mf : ℝ) * ‖u‖[f; x] ^ (3 : ℕ)) :
    ∀ d v : E,
      |inner ℝ v ((fderiv ℝ (hessian f) x d) v)| ≤
        2 * (Mf : ℝ) * ‖d‖[f; x] * inner ℝ v (hessian f x v) := by
  intro d v
  have hv_quad_nonneg : 0 ≤ inner ℝ v (hessian f x v) :=
    hxPos.inner_nonneg_right v
  have hv_sq :
      ‖v‖[f; x] ^ (2 : ℕ) = inner ℝ v (hessian f x v) :=
    sq_hessianLocalNorm_eq_inner_of_nonneg hv_quad_nonneg
  have hiter :=
    abs_iteratedFDeriv_three_dvv_le
      (Mf := Mf) (f := f) (x := x) hcontAt hxPos hdiag_x d v
  have hpair :
      inner ℝ v ((fderiv ℝ (hessian f) x d) v) = iteratedFDeriv ℝ 3 f x ![d, v, v] := by
    rw [real_inner_comm]
    exact fderiv_hessian_apply_inner
      (f := f) (x := x) (d := d) (w := v) (v := v) hcontAt
  -- Rewrite the mixed iterated-derivative bound through the scalar Hessian-direction pairing.
  calc
    |inner ℝ v ((fderiv ℝ (hessian f) x d) v)|
        = |iteratedFDeriv ℝ 3 f x ![d, v, v]| := by
            rw [hpair]
    _ ≤ 2 * (Mf : ℝ) * ‖d‖[f; x] * ‖v‖[f; x] ^ (2 : ℕ) := hiter
    _ = 2 * (Mf : ℝ) * ‖d‖[f; x] * inner ℝ v (hessian f x v) := by
          rw [hv_sq]

namespace IsSelfConcordantOnWith

/-- At each domain point of a self-concordant function, the directional Hessian derivative is
bounded above in Loewner order by twice the self-concordance constant times the Hessian local
norm of the direction times the Hessian. -/
theorem fderiv_hessian_le
    (hself : IsSelfConcordantOnWith dom Mf f) {x : E} (hx : x ∈ dom) (u : E) :
    fderiv ℝ (hessian f) x u ≤
      (2 * (Mf : ℝ) * ‖u‖[f; x]) • hessian f x := by
  have hcontAt : ContDiffAt ℝ 3 f x :=
    hself.contDiffOn.contDiffAt (hself.isOpen_domain.mem_nhds hx)
  have hxPos : (hessian f x).IsPositive := hself.hessian_isPositive hx
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
  constructor
  · -- The gap operator is symmetric because both the Hessian and its directional derivative are.
    intro v w
    have hhessSymm : inner ℝ (hessian f x v) w = inner ℝ v (hessian f x w) := by
      simpa using hxPos.isSymmetric v w
    have hderivSymm :
        inner ℝ (fderiv ℝ (hessian f) x u v) w =
          inner ℝ v (fderiv ℝ (hessian f) x u w) := by
      simpa using
        (third_derivative_operator_isSymmetric (f := f) (x := x) (d := u) hcontAt) v w
    calc
      inner ℝ (((2 * (Mf : ℝ) * ‖u‖[f; x]) • hessian f x - fderiv ℝ (hessian f) x u) v) w
          = (2 * (Mf : ℝ) * ‖u‖[f; x]) * inner ℝ (hessian f x v) w -
              inner ℝ (fderiv ℝ (hessian f) x u v) w := by
                simp [inner_sub_left, real_inner_smul_left]
      _ = (2 * (Mf : ℝ) * ‖u‖[f; x]) * inner ℝ v (hessian f x w) -
            inner ℝ v (fderiv ℝ (hessian f) x u w) := by
              rw [hhessSymm, hderivSymm]
      _ = inner ℝ v
            (((2 * (Mf : ℝ) * ‖u‖[f; x]) • hessian f x - fderiv ℝ (hessian f) x u) w) := by
              simp [inner_sub_right, inner_smul_right]
  · intro v
    have hpairBound :
        |inner ℝ v ((fderiv ℝ (hessian f) x u) v)| ≤
          2 * (Mf : ℝ) * ‖u‖[f; x] * inner ℝ v (hessian f x v) :=
      mixed_hessian_pairing_bound_of_third_deriv_bound
        (Mf := Mf) (f := f) (x := x) hcontAt hxPos (fun z ↦ hself.third_deriv_bound hx z) u v
    have hle :
        inner ℝ v ((fderiv ℝ (hessian f) x u) v) ≤
          2 * (Mf : ℝ) * ‖u‖[f; x] * inner ℝ v (hessian f x v) :=
      (abs_le.mp hpairBound).2
    -- Testing the gap operator on `v` reduces to the scalar mixed bound above.
    rw [real_inner_comm]
    simpa [inner_sub_right, inner_smul_right] using sub_nonneg.mpr hle

/-- A convex `C³` function on an open domain is self-concordant if its directional Hessian
derivative satisfies the Loewner bound in every direction at each domain point. -/
theorem of_fderiv_hessian_le
    (h_open : IsOpen dom) (h_contDiff : ContDiffOn ℝ 3 f dom) (h_convexOn : ConvexOn ℝ dom f)
    (hoperator : ∀ ⦃x : E⦄ (_hx : x ∈ dom) (u : E),
      fderiv ℝ (hessian f) x u ≤
        (2 * (Mf : ℝ) * ‖u‖[f; x]) • hessian f x) :
    IsSelfConcordantOnWith dom Mf f := by
  refine
    { isOpen_domain := h_open
      contDiffOn := h_contDiff
      convexOn := h_convexOn
      third_deriv_bound := ?_ }
  intro x hx u
  have hC2 : ContDiffOn ℝ 2 f dom := h_contDiff.of_le (by norm_num)
  have hxPos : (hessian f x).IsPositive :=
    ((Hessian.convexOn_iff_hessian_isPositive h_open h_convexOn.1 hC2).1 h_convexOn) x hx
  have hcontAt : ContDiffAt ℝ 3 f x := h_contDiff.contDiffAt (h_open.mem_nhds hx)
  have hpair :
      inner ℝ u ((fderiv ℝ (hessian f) x u) u) = iteratedFDeriv ℝ 3 f x ![u, u, u] := by
    rw [real_inner_comm]
    exact fderiv_hessian_apply_inner (f := f) (x := x) (d := u) (w := u) (v := u) hcontAt
  have hu_quad_nonneg : 0 ≤ inner ℝ u (hessian f x u) :=
    hxPos.inner_nonneg_right u
  have hu_sq :
      ‖u‖[f; x] ^ (2 : ℕ) = inner ℝ u (hessian f x u) :=
    sq_hessianLocalNorm_eq_inner_of_nonneg hu_quad_nonneg
  have hupper_operator := hoperator hx u
  have hlower_operator := hoperator hx (-u)
  rw [ContinuousLinearMap.le_def] at hupper_operator hlower_operator
  have hupper_scalar :
      inner ℝ u ((fderiv ℝ (hessian f) x u) u) ≤
        2 * (Mf : ℝ) * ‖u‖[f; x] ^ (3 : ℕ) := by
    have hrewrite :
        0 ≤
          (2 * (Mf : ℝ) * ‖u‖[f; x]) * inner ℝ u (hessian f x u) -
            inner ℝ u ((fderiv ℝ (hessian f) x u) u) := by
      simpa [inner_sub_right, inner_smul_right] using hupper_operator.inner_nonneg_right u
    calc
      inner ℝ u ((fderiv ℝ (hessian f) x u) u)
          ≤ (2 * (Mf : ℝ) * ‖u‖[f; x]) * inner ℝ u (hessian f x u) := by
              linarith
      _ = (2 * (Mf : ℝ) * ‖u‖[f; x]) * ‖u‖[f; x] ^ (2 : ℕ) := by
            rw [← hu_sq]
      _ = 2 * (Mf : ℝ) * ‖u‖[f; x] ^ (3 : ℕ) := by
            ring_nf
  have hlower_scalar :
      -(2 * (Mf : ℝ) * ‖u‖[f; x] ^ (3 : ℕ)) ≤
        inner ℝ u ((fderiv ℝ (hessian f) x u) u) := by
    have hrewrite :
        0 ≤
          (2 * (Mf : ℝ) * ‖-u‖[f; x]) * inner ℝ u (hessian f x u) +
            inner ℝ u ((fderiv ℝ (hessian f) x u) u) := by
      have hneg :
          fderiv ℝ (hessian f) x (-u) = -fderiv ℝ (hessian f) x u := by
        simpa using (fderiv ℝ (hessian f) x).map_neg u
      simpa [hneg, hessianLocalNorm_neg, inner_sub_right, inner_add_right, inner_smul_right]
        using hlower_operator.inner_nonneg_right u
    have hrewrite_cube :
        (2 * (Mf : ℝ) * ‖-u‖[f; x]) * inner ℝ u (hessian f x u) =
          2 * (Mf : ℝ) * ‖u‖[f; x] ^ (3 : ℕ) := by
      rw [hessianLocalNorm_neg, ← hu_sq]
      ring_nf
    linarith
  have habs :
      |inner ℝ u ((fderiv ℝ (hessian f) x u) u)| ≤
        2 * (Mf : ℝ) * ‖u‖[f; x] ^ (3 : ℕ) := by
    exact abs_le.mpr ⟨hlower_scalar, hupper_scalar⟩
  have hconst : (fun _ : Fin 3 ↦ u) = ![u, u, u] := by
    ext i
    fin_cases i <;> rfl
  -- The repeated Hessian-direction pairing is the diagonal third Fréchet derivative.
  rw [ReasLib.thirdDirectionalFDeriv, hconst, ← hpair]
  exact habs

end IsSelfConcordantOnWith

/-- For a convex `C³` function on an open domain, self-concordance is equivalent to bounding
the directional Hessian derivative above in Loewner order by twice the self-concordance constant
times the Hessian local norm of the direction times the Hessian. -/
theorem isSelfConcordantOnWith_iff_fderiv_hessian_le
    (h_open : IsOpen dom) (h_contDiff : ContDiffOn ℝ 3 f dom) (h_convexOn : ConvexOn ℝ dom f) :
    IsSelfConcordantOnWith dom Mf f ↔
      ∀ ⦃x : E⦄ (_hx : x ∈ dom) (u : E),
        fderiv ℝ (hessian f) x u ≤
          (2 * (Mf : ℝ) * ‖u‖[f; x]) • hessian f x := by
  constructor
  · intro hself x hx u
    exact hself.fderiv_hessian_le hx u
  · intro hoperator
    exact
      IsSelfConcordantOnWith.of_fderiv_hessian_le
        h_open h_contDiff h_convexOn hoperator

/-- On an open C³ domain, the line derivative bound gives the diagonal Fréchet bound at each point. -/
private theorem iteratedFDeriv_diagonal_bound_at_point
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hdom_open : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    (hdiag : ∀ {x : E} (hx : x ∈ dom) (u : E),
      |thirdDirectionalDerivative f x u| ≤
        2 * (Mf : ℝ) * ‖u‖[f; x] ^ (3 : ℕ))
    {x : E} (hx : x ∈ dom) :
    ∀ u : E,
      |ReasLib.thirdDirectionalFDeriv f x u| ≤
        2 * (Mf : ℝ) * ‖u‖[f; x] ^ (3 : ℕ) := by
  intro u
  unfold ReasLib.thirdDirectionalFDeriv
  rw [← thirdDirectionalDerivative_eq_iteratedFDeriv_of_mem hdom_open hcont hx]
  exact hdiag hx u

/-- The square of the Hessian local norm satisfies the parallelogram
identity coming from the underlying Hessian quadratic form. -/
private theorem hessianLocalNorm_parallelogram_sq
    {f : E → ℝ} {x u v : E} (hxPos : (hessian f x).IsPositive) :
    ‖u + v‖[f; x] ^ (2 : ℕ) + ‖u - v‖[f; x] ^ (2 : ℕ) =
      2 * (‖u‖[f; x] ^ (2 : ℕ) + ‖v‖[f; x] ^ (2 : ℕ)) := by
  -- Expand the local norms back to the Hessian quadratic form and cancel the mixed terms.
  rw [sq_hessianLocalNorm_eq_inner_of_nonneg (f := f) (x := x) (u := u + v)
      (hxPos.inner_nonneg_right (u + v))]
  rw [sq_hessianLocalNorm_eq_inner_of_nonneg (f := f) (x := x) (u := u - v)
      (hxPos.inner_nonneg_right (u - v))]
  rw [sq_hessianLocalNorm_eq_inner_of_nonneg (f := f) (x := x) (u := u)
      (hxPos.inner_nonneg_right u)]
  rw [sq_hessianLocalNorm_eq_inner_of_nonneg (f := f) (x := x) (u := v)
      (hxPos.inner_nonneg_right v)]
  simp [map_add, map_sub, sub_eq_add_neg, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right] <;> ring

/-- A symmetric trilinear form recovers its `(u,w,w)` coefficient from
the three diagonal samples at the `±60°` unit-circle directions around `u`. -/
private lemma symmetricTrilinear_sixtyDegreeInterpolation
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (hswap12 : ∀ a b c : E, T ![a, b, c] = T ![b, a, c])
    (hswap23 : ∀ a b c : E, T ![a, b, c] = T ![a, c, b])
    (u w : E) :
    T ![u, w, w] =
      (4 / 9 : ℝ) *
          (T ![(1 / 2 : ℝ) • u + (Real.sqrt 3 / 2 : ℝ) • w,
              (1 / 2 : ℝ) • u + (Real.sqrt 3 / 2 : ℝ) • w,
              (1 / 2 : ℝ) • u + (Real.sqrt 3 / 2 : ℝ) • w] +
            T ![(1 / 2 : ℝ) • u - (Real.sqrt 3 / 2 : ℝ) • w,
              (1 / 2 : ℝ) • u - (Real.sqrt 3 / 2 : ℝ) • w,
              (1 / 2 : ℝ) • u - (Real.sqrt 3 / 2 : ℝ) • w]) -
        (1 / 9 : ℝ) * T ![u, u, u] := by
  have hcentered :=
    symmetricTrilinear_centeredSecondDifference T hswap12 hswap23 u w (Real.sqrt 3)
  have hplusScale :
      T ![u + Real.sqrt 3 • w, u + Real.sqrt 3 • w, u + Real.sqrt 3 • w] =
        8 *
          T ![(1 / 2 : ℝ) • u + (Real.sqrt 3 / 2 : ℝ) • w,
            (1 / 2 : ℝ) • u + (Real.sqrt 3 / 2 : ℝ) • w,
            (1 / 2 : ℝ) • u + (Real.sqrt 3 / 2 : ℝ) • w] := by
    -- Rewrite the `+√3` direction as twice the normalized `+60°` unit-circle direction.
    have huv :
        u + Real.sqrt 3 • w =
          (2 : ℝ) • ((1 / 2 : ℝ) • u + (Real.sqrt 3 / 2 : ℝ) • w) := by
      simp only [smul_add, smul_smul]
      norm_num <;> ring_nf
    rw [huv]
    rw [trilinearApplySmulFirst, trilinearApplySmulSecond, trilinearApplySmulThird]
    ring
  have hminusScale :
      T ![u - Real.sqrt 3 • w, u - Real.sqrt 3 • w, u - Real.sqrt 3 • w] =
        8 *
          T ![(1 / 2 : ℝ) • u - (Real.sqrt 3 / 2 : ℝ) • w,
            (1 / 2 : ℝ) • u - (Real.sqrt 3 / 2 : ℝ) • w,
            (1 / 2 : ℝ) • u - (Real.sqrt 3 / 2 : ℝ) • w] := by
    -- The reflected `-60°` direction scales in the same way.
    have huv :
        u - Real.sqrt 3 • w =
          (2 : ℝ) • ((1 / 2 : ℝ) • u - (Real.sqrt 3 / 2 : ℝ) • w) := by
      simp only [smul_sub, smul_smul]
      norm_num <;> ring_nf
    rw [huv]
    rw [trilinearApplySmulFirst, trilinearApplySmulSecond, trilinearApplySmulThird]
    ring
  -- Substitute the normalized `±60°` samples into the centered second-difference identity and
  -- solve the resulting scalar equation for `T[u,w,w]`.
  rw [hplusScale, hminusScale] at hcentered
  have hsqrt_sq : (Real.sqrt 3) ^ (2 : ℕ) = 3 := by
    exact Real.sq_sqrt (by positivity)
  have hcentered' :
      18 * T ![u, w, w] =
        8 *
          (T ![(1 / 2 : ℝ) • u + (Real.sqrt 3 / 2 : ℝ) • w,
              (1 / 2 : ℝ) • u + (Real.sqrt 3 / 2 : ℝ) • w,
              (1 / 2 : ℝ) • u + (Real.sqrt 3 / 2 : ℝ) • w] +
            T ![(1 / 2 : ℝ) • u - (Real.sqrt 3 / 2 : ℝ) • w,
              (1 / 2 : ℝ) • u - (Real.sqrt 3 / 2 : ℝ) • w,
              (1 / 2 : ℝ) • u - (Real.sqrt 3 / 2 : ℝ) • w]) -
          2 * T ![u, u, u] := by
    rw [hsqrt_sq] at hcentered
    linarith
  linarith

/-- Once the sharp repeated-slot estimate
`|T[u₁, v, v]| ≤ C ‖u₁‖[f; x] ‖v‖[f; x]^2` is available, bilinear polarization in the last two
slots upgrades it to the full mixed bound whenever the last two local norms are nonzero. -/
private lemma iteratedFDeriv_mixed_bound_of_dvv_bound
    {dom : Set E} {Mf : NNReal} {f : E → ℝ} {x u₁ u₂ u₃ : E}
    (hdom_open : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    (hx : x ∈ dom)
    (hxPos : (hessian f x).IsPositive)
    (hu₂ : ‖u₂‖[f; x] ≠ 0)
    (hu₃ : ‖u₃‖[f; x] ≠ 0)
    (hdvv : ∀ d v : E,
      |iteratedFDeriv ℝ 3 f x ![d, v, v]| ≤
        2 * (Mf : ℝ) * ‖d‖[f; x] * ‖v‖[f; x] ^ (2 : ℕ)) :
    |iteratedFDeriv ℝ 3 f x ![u₁, u₂, u₃]| ≤
      2 * (Mf : ℝ) * ‖u₁‖[f; x] * ‖u₂‖[f; x] * ‖u₃‖[f; x] := by
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ := iteratedFDeriv ℝ 3 f x
  let n₂ : ℝ := ‖u₂‖[f; x]
  let n₃ : ℝ := ‖u₃‖[f; x]
  have hn₂_pos : 0 < n₂ := by
    dsimp [n₂]
    exact lt_of_le_of_ne (hessianLocalNorm_nonneg f x u₂) (by simpa using hu₂.symm)
  have hn₃_pos : 0 < n₃ := by
    dsimp [n₃]
    exact lt_of_le_of_ne (hessianLocalNorm_nonneg f x u₃) (by simpa using hu₃.symm)
  let a : ℝ := Real.sqrt (n₃ / n₂)
  let b : ℝ := Real.sqrt (n₂ / n₃)
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    exact Real.sqrt_nonneg _
  have hb_nonneg : 0 ≤ b := by
    dsimp [b]
    exact Real.sqrt_nonneg _
  have ha_sq : a ^ (2 : ℕ) = n₃ / n₂ := by
    dsimp [a]
    rw [Real.sq_sqrt]
    positivity
  have hb_sq : b ^ (2 : ℕ) = n₂ / n₃ := by
    dsimp [b]
    rw [Real.sq_sqrt]
    positivity
  have hab_sq : (a * b) ^ (2 : ℕ) = 1 := by
    calc
      (a * b) ^ (2 : ℕ) = a ^ (2 : ℕ) * b ^ (2 : ℕ) := by ring
      _ = (n₃ / n₂) * (n₂ / n₃) := by rw [ha_sq, hb_sq]
      _ = 1 := by field_simp [hn₂_pos.ne', hn₃_pos.ne']
  have hab_nonneg : 0 ≤ a * b := by positivity
  have hab : a * b = 1 := by
    nlinarith [hab_sq]
  have hswap23 :
      ∀ d v w : E, T ![d, v, w] = T ![d, w, v] := by
    intro d v w
    exact iteratedFDeriv_three_swap23_at (hcont.contDiffAt (hdom_open.mem_nhds hx))
  have hpolar :
      T ![u₁, a • u₂ + b • u₃, a • u₂ + b • u₃] -
          T ![u₁, a • u₂ - b • u₃, a • u₂ - b • u₃] =
        4 * (a * b) * T ![u₁, u₂, u₃] := by
    have hplus :
        T ![u₁, a • u₂ + b • u₃, a • u₂ + b • u₃] =
          a ^ (2 : ℕ) * T ![u₁, u₂, u₂] +
            a * b * T ![u₁, u₂, u₃] +
              a * b * T ![u₁, u₃, u₂] +
                b ^ (2 : ℕ) * T ![u₁, u₃, u₃] := by
      -- Expand the two quadratic slots and collect the four monomials.
      simp only [trilinearApplyAddSecond, trilinearApplyAddThird, trilinearApplySmulThird,
        trilinearApplySmulSecond]
      ring
    have hminus :
        T ![u₁, a • u₂ - b • u₃, a • u₂ - b • u₃] =
          a ^ (2 : ℕ) * T ![u₁, u₂, u₂] -
            a * b * T ![u₁, u₂, u₃] -
              a * b * T ![u₁, u₃, u₂] +
                b ^ (2 : ℕ) * T ![u₁, u₃, u₃] := by
      -- The reflected quadratic slot flips only the cross terms.
      rw [show a • u₂ - b • u₃ = a • u₂ + (-b) • u₃ by simp [sub_eq_add_neg]]
      simp only [trilinearApplyAddSecond, trilinearApplyAddThird, trilinearApplySmulThird,
        trilinearApplySmulSecond]
      ring
    rw [hplus, hminus, hswap23 u₁ u₃ u₂]
    ring
  have hnorm_a : ‖a • u₂‖[f; x] = a * n₂ := by
    -- The chosen rescaling is nonnegative, so the absolute value disappears.
    dsimp [n₂]
    rw [hessianLocalNorm_smul_eq_abs_of_isPositive (f := f) (x := x) (u := u₂) hxPos]
    simp [abs_of_nonneg ha_nonneg]
  have hnorm_b : ‖b • u₃‖[f; x] = b * n₃ := by
    dsimp [n₃]
    rw [hessianLocalNorm_smul_eq_abs_of_isPositive (f := f) (x := x) (u := u₃) hxPos]
    simp [abs_of_nonneg hb_nonneg]
  have hnorm_sum :
      ‖a • u₂ + b • u₃‖[f; x] ^ (2 : ℕ) + ‖a • u₂ - b • u₃‖[f; x] ^ (2 : ℕ) =
        4 * n₂ * n₃ := by
    have hpar :=
      hessianLocalNorm_parallelogram_sq
        (f := f) (x := x) (u := a • u₂) (v := b • u₃) hxPos
    rw [hnorm_a, hnorm_b] at hpar
    calc
      ‖a • u₂ + b • u₃‖[f; x] ^ (2 : ℕ) + ‖a • u₂ - b • u₃‖[f; x] ^ (2 : ℕ)
          = 2 * ((a * n₂) ^ (2 : ℕ) + (b * n₃) ^ (2 : ℕ)) := hpar
      _ = 4 * n₂ * n₃ := by
            calc
              2 * ((a * n₂) ^ (2 : ℕ) + (b * n₃) ^ (2 : ℕ))
                  = 2 * (a ^ (2 : ℕ) * n₂ ^ (2 : ℕ) + b ^ (2 : ℕ) * n₃ ^ (2 : ℕ)) := by
                      ring
              _ = 2 * ((n₃ / n₂) * n₂ ^ (2 : ℕ) + (n₂ / n₃) * n₃ ^ (2 : ℕ)) := by
                    rw [ha_sq, hb_sq]
              _ = 4 * n₂ * n₃ := by
                    field_simp [pow_two, hn₂_pos.ne', hn₃_pos.ne'] <;> ring
  have hfour :
      |4 * T ![u₁, u₂, u₃]| ≤
        8 * (Mf : ℝ) * ‖u₁‖[f; x] * n₂ * n₃ := by
    have hpolar' :
        T ![u₁, a • u₂ + b • u₃, a • u₂ + b • u₃] -
            T ![u₁, a • u₂ - b • u₃, a • u₂ - b • u₃] =
          4 * T ![u₁, u₂, u₃] := by
      simpa [hab] using hpolar
    rw [← hpolar']
    calc
      |T ![u₁, a • u₂ + b • u₃, a • u₂ + b • u₃] -
          T ![u₁, a • u₂ - b • u₃, a • u₂ - b • u₃]|
          ≤ |T ![u₁, a • u₂ + b • u₃, a • u₂ + b • u₃]| +
              |T ![u₁, a • u₂ - b • u₃, a • u₂ - b • u₃]| := by
                simpa using
                  (abs_sub_le (T ![u₁, a • u₂ + b • u₃, a • u₂ + b • u₃]) 0
                    (T ![u₁, a • u₂ - b • u₃, a • u₂ - b • u₃]))
      _ ≤ 2 * (Mf : ℝ) * ‖u₁‖[f; x] * ‖a • u₂ + b • u₃‖[f; x] ^ (2 : ℕ) +
            2 * (Mf : ℝ) * ‖u₁‖[f; x] * ‖a • u₂ - b • u₃‖[f; x] ^ (2 : ℕ) := by
          gcongr
          · exact hdvv u₁ (a • u₂ + b • u₃)
          · exact hdvv u₁ (a • u₂ - b • u₃)
      _ = 2 * (Mf : ℝ) * ‖u₁‖[f; x] *
            (‖a • u₂ + b • u₃‖[f; x] ^ (2 : ℕ) +
              ‖a • u₂ - b • u₃‖[f; x] ^ (2 : ℕ)) := by ring
      _ = 8 * (Mf : ℝ) * ‖u₁‖[f; x] * n₂ * n₃ := by rw [hnorm_sum]; ring
  have hfour' :
      4 * |T ![u₁, u₂, u₃]| ≤
        8 * (Mf : ℝ) * ‖u₁‖[f; x] * n₂ * n₃ := by
    have hleft : |4 * T ![u₁, u₂, u₃]| = 4 * |T ![u₁, u₂, u₃]| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (4 : ℝ) by norm_num)]
    rwa [hleft] at hfour
  dsimp [T, n₂, n₃] at hfour' ⊢
  nlinarith [hfour']

/-- For a `C³` function with positive-semidefinite Hessian on an open set `dom`, the
diagonal cubic bound in the definition of `M_f`-self-concordance is equivalent to the full
trilinear estimate on the third derivative. -/
theorem diagonal_bound_iff_trilinear_bound
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hdom_open : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    (hH : ∀ {x : E} (hx : x ∈ dom), (hessian f x).IsPositive) :
    (∀ {x : E} (hx : x ∈ dom) (u : E),
      |thirdDirectionalDerivative f x u| ≤
        2 * (Mf : ℝ) * ‖u‖[f; x] ^ (3 : ℕ)) ↔
      ∀ {x : E} (hx : x ∈ dom) (u₁ u₂ u₃ : E),
        |iteratedFDeriv ℝ 3 f x ![u₁, u₂, u₃]| ≤
          2 * (Mf : ℝ) * ‖u₁‖[f; x] * ‖u₂‖[f; x] * ‖u₃‖[f; x] := by
  constructor
  · intro hdiag x hx u₁ u₂ u₃
    have hcontAt : ContDiffAt ℝ 3 f x := hcont.contDiffAt (hdom_open.mem_nhds hx)
    have hxPos : (hessian f x).IsPositive := hH hx
    have hdiagAt := iteratedFDeriv_diagonal_bound_at_point hdom_open hcont hdiag hx
    have hswap12 :
        iteratedFDeriv ℝ 3 f x ![u₁, u₂, u₃] =
          iteratedFDeriv ℝ 3 f x ![u₂, u₁, u₃] :=
      iteratedFDeriv_three_swap12_at hcontAt
    have hswap23 :
        iteratedFDeriv ℝ 3 f x ![u₁, u₂, u₃] =
          iteratedFDeriv ℝ 3 f x ![u₁, u₃, u₂] :=
      iteratedFDeriv_three_swap23_at hcontAt
    by_cases hu₁ : ‖u₁‖[f; x] = 0
    · -- First discharge the radical cases exactly as in the source proof: if one direction has
      -- zero local norm, factor through the Hessian radical and the trilinear map vanishes.
      have hu₁_ann :
          ∀ z : E, inner ℝ u₁ (hessian f x z) = 0 :=
        (hessian_localRadical_iff_annihilates_hessian (f := f) (x := x) (u := u₁) hxPos).1 hu₁
      have hzero :
          iteratedFDeriv ℝ 3 f x ![u₁, u₂, u₃] = 0 :=
        iteratedFDeriv_firstSlot_zero_of_hessian_localRadical
          (Mf := Mf) (f := f) (x := x) (u := u₁) (v := u₂) (w := u₃)
          hcontAt hxPos hdiagAt hu₁_ann
      rw [hzero, hu₁]
      simp
    by_cases hu₂ : ‖u₂‖[f; x] = 0
    · have hu₂_ann :
          ∀ z : E, inner ℝ u₂ (hessian f x z) = 0 :=
        (hessian_localRadical_iff_annihilates_hessian (f := f) (x := x) (u := u₂) hxPos).1 hu₂
      have hzero_first :
          iteratedFDeriv ℝ 3 f x ![u₂, u₁, u₃] = 0 :=
        iteratedFDeriv_firstSlot_zero_of_hessian_localRadical
          (Mf := Mf) (f := f) (x := x) (u := u₂) (v := u₁) (w := u₃)
          hcontAt hxPos hdiagAt hu₂_ann
      have hzero :
          iteratedFDeriv ℝ 3 f x ![u₁, u₂, u₃] = 0 := by
        calc
          iteratedFDeriv ℝ 3 f x ![u₁, u₂, u₃]
              = iteratedFDeriv ℝ 3 f x ![u₂, u₁, u₃] := hswap12
          _ = 0 := hzero_first
      rw [hzero, hu₂]
      simp
    by_cases hu₃ : ‖u₃‖[f; x] = 0
    · have hu₃_ann :
          ∀ z : E, inner ℝ u₃ (hessian f x z) = 0 :=
        (hessian_localRadical_iff_annihilates_hessian (f := f) (x := x) (u := u₃) hxPos).1 hu₃
      have hzero_first :
          iteratedFDeriv ℝ 3 f x ![u₃, u₁, u₂] = 0 :=
        iteratedFDeriv_firstSlot_zero_of_hessian_localRadical
          (Mf := Mf) (f := f) (x := x) (u := u₃) (v := u₁) (w := u₂)
          hcontAt hxPos hdiagAt hu₃_ann
      have hzero :
          iteratedFDeriv ℝ 3 f x ![u₁, u₂, u₃] = 0 := by
        calc
          iteratedFDeriv ℝ 3 f x ![u₁, u₂, u₃]
              = iteratedFDeriv ℝ 3 f x ![u₁, u₃, u₂] := hswap23
          _ = iteratedFDeriv ℝ 3 f x ![u₃, u₁, u₂] :=
            iteratedFDeriv_three_swap12_at
              (f := f) (x := x) (u₁ := u₁) (u₂ := u₃) (u₃ := u₂) hcontAt
          _ = 0 := hzero_first
      rw [hzero, hu₃]
      simp
    have hdvv :
        ∀ d v : E,
          |iteratedFDeriv ℝ 3 f x ![d, v, v]| ≤
            2 * (Mf : ℝ) * ‖d‖[f; x] * ‖v‖[f; x] ^ (2 : ℕ) :=
      abs_iteratedFDeriv_three_dvv_le hcontAt hxPos hdiagAt
    exact iteratedFDeriv_mixed_bound_of_dvv_bound
      (dom := dom) (Mf := Mf) (f := f) (x := x)
      (u₁ := u₁) (u₂ := u₂) (u₃ := u₃)
      hdom_open hcont hx hxPos hu₂ hu₃ hdvv
  · intro htrilinear x hx u
    -- Specialize the mixed estimate to the diagonal and rewrite back to the source-facing owner.
    have hcontAt : ContDiffAt ℝ 3 f x := hcont.contDiffAt (hdom_open.mem_nhds hx)
    have hdiag : |iteratedFDeriv ℝ 3 f x ![u, u, u]| ≤
        2 * (Mf : ℝ) * ‖u‖[f; x] * ‖u‖[f; x] * ‖u‖[f; x] :=
      htrilinear hx u u u
    rw [thirdDirectionalDerivative_eq_iteratedFDeriv hcontAt]
    have hconst : (fun _ : Fin 3 => u) = ![u, u, u] := by
      ext i
      fin_cases i <;> rfl
    simpa [hconst, pow_succ, mul_assoc] using hdiag

/-- A self-concordant function satisfies the full trilinear third-derivative estimate on its
domain. -/
theorem IsSelfConcordantOnWith.iteratedFDeriv_bound
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hself : IsSelfConcordantOnWith dom Mf f) {x : E} (hx : x ∈ dom) (u₁ u₂ u₃ : E) :
    |iteratedFDeriv ℝ 3 f x ![u₁, u₂, u₃]| ≤
      2 * (Mf : ℝ) * ‖u₁‖[f; x] * ‖u₂‖[f; x] * ‖u₃‖[f; x] := by
  apply (diagonal_bound_iff_trilinear_bound hself.isOpen_domain hself.contDiffOn
    (fun hy ↦ hself.hessian_isPositive hy)).mp _ hx u₁ u₂ u₃
  intro y hy u
  rw [thirdDirectionalDerivative_eq_iteratedFDeriv_of_mem hself.isOpen_domain hself.contDiffOn hy]
  exact hself.third_deriv_bound hy u

open scoped DikinEllipsoidNotation

/-- The exact Dikin factor is positive under the open-Dikin
hypothesis. -/
private lemma exact_local_radius_factor_pos
    {Mf : NNReal} {f : E → ℝ} {x y : E}
    (hy : y ∈ W⁰[f; x](1 / (Mf : ℝ))) :
    0 < 1 - (Mf : ℝ) * ‖y - x‖[f; x] := by
  -- First isolate the exact-radius estimate forced by the Dikin-step hypothesis.
  have hρ_lt_inv : ‖y - x‖[f; x] < 1 / (Mf : ℝ) :=
    (mem_openDikinEllipsoid_iff f x y _).mp hy
  have hρ_nonneg : 0 ≤ ‖y - x‖[f; x] := hessianLocalNorm_nonneg f x (y - x)
  have hMf_nonneg : 0 ≤ (Mf : ℝ) := Mf.2
  have hMf_pos : 0 < (Mf : ℝ) := by
    -- If `Mf = 0`, the reciprocal-radius inequality would force a negative local norm.
    by_contra hMf_nonpos
    have hMf_eq_zero : (Mf : ℝ) = 0 := le_antisymm (le_of_not_gt hMf_nonpos) hMf_nonneg
    have hρ_lt_zero : ‖y - x‖[f; x] < 0 := by
      simpa [hMf_eq_zero] using hρ_lt_inv
    exact not_lt_of_ge hρ_nonneg hρ_lt_zero
  have hmul_lt_one : (Mf : ℝ) * ‖y - x‖[f; x] < 1 := by
    -- Multiply the exact-radius estimate by the positive constant `Mf`.
    have hmul : ‖y - x‖[f; x] * (Mf : ℝ) < 1 := by
      exact (lt_div_iff₀ hMf_pos).1 hρ_lt_inv
    simpa [mul_comm] using hmul
  linarith

/-- Once the endpoint scalar quadratic-form bounds are available in
every direction, the corresponding Loewner-order inequalities follow. -/
private lemma loewner_bounds_of_scalarized_hessian_bounds
    {f : E → ℝ} {x y : E} {coeff : ℝ}
    (hxPos : (hessian f x).IsPositive) (hyPos : (hessian f y).IsPositive)
    (hlower :
      ∀ v : E, coeff * inner ℝ v (hessian f x v) ≤ inner ℝ v (hessian f y v))
    (hupper :
      ∀ v : E, inner ℝ v (hessian f y v) ≤ coeff⁻¹ * inner ℝ v (hessian f x v)) :
    coeff • hessian f x ≤ hessian f y ∧
      hessian f y ≤ coeff⁻¹ • hessian f x := by
  constructor
  · -- Rewrite the lower Loewner claim as positivity of `∇²f(y) - coeff • ∇²f(x)`.
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
    constructor
    · intro u v
      have hySymm : inner ℝ (hessian f y u) v = inner ℝ u (hessian f y v) := by
        simpa using hyPos.isSymmetric u v
      have hxSymm : inner ℝ (hessian f x u) v = inner ℝ u (hessian f x v) := by
        simpa using hxPos.isSymmetric u v
      calc
        inner ℝ ((hessian f y - coeff • hessian f x) u) v =
            inner ℝ (hessian f y u) v - coeff * inner ℝ (hessian f x u) v := by
              simp [inner_sub_left, inner_smul_left]
        _ =
            inner ℝ u (hessian f y v) - coeff * inner ℝ u (hessian f x v) := by
              rw [hySymm, hxSymm]
        _ = inner ℝ u ((hessian f y - coeff • hessian f x) v) := by
              simp [inner_sub_right, inner_smul_right]
    · intro u
      have hySymm : inner ℝ (hessian f y u) u = inner ℝ u (hessian f y u) := by
        simpa using hyPos.isSymmetric u u
      have hxSymm : inner ℝ (hessian f x u) u = inner ℝ u (hessian f x u) := by
        simpa using hxPos.isSymmetric u u
      have hrewrite :
          inner ℝ ((hessian f y - coeff • hessian f x) u) u =
            inner ℝ u (hessian f y u) - coeff * inner ℝ u (hessian f x u) := by
        calc
          inner ℝ ((hessian f y - coeff • hessian f x) u) u
              = inner ℝ (hessian f y u) u - coeff * inner ℝ (hessian f x u) u := by
                  simp [inner_sub_left, inner_smul_left]
          _ = inner ℝ u (hessian f y u) - coeff * inner ℝ u (hessian f x u) := by
                  rw [hySymm, hxSymm]
      rw [hrewrite]
      linarith [hlower u]
  · -- Rewrite the upper Loewner claim as positivity of `coeff⁻¹ • ∇²f(x) - ∇²f(y)`.
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
    constructor
    · intro u v
      have hxSymm : inner ℝ (hessian f x u) v = inner ℝ u (hessian f x v) := by
        simpa using hxPos.isSymmetric u v
      have hySymm : inner ℝ (hessian f y u) v = inner ℝ u (hessian f y v) := by
        simpa using hyPos.isSymmetric u v
      calc
        inner ℝ ((coeff⁻¹ • hessian f x - hessian f y) u) v =
            coeff⁻¹ * inner ℝ (hessian f x u) v - inner ℝ (hessian f y u) v := by
              simp [inner_sub_left, inner_smul_left]
        _ =
            coeff⁻¹ * inner ℝ u (hessian f x v) - inner ℝ u (hessian f y v) := by
              rw [hxSymm, hySymm]
        _ = inner ℝ u ((coeff⁻¹ • hessian f x - hessian f y) v) := by
              simp [inner_sub_right, inner_smul_right]
    · intro u
      have hxSymm : inner ℝ (hessian f x u) u = inner ℝ u (hessian f x u) := by
        simpa using hxPos.isSymmetric u u
      have hySymm : inner ℝ (hessian f y u) u = inner ℝ u (hessian f y u) := by
        simpa using hyPos.isSymmetric u u
      have hrewrite :
          inner ℝ ((coeff⁻¹ • hessian f x - hessian f y) u) u =
            coeff⁻¹ * inner ℝ u (hessian f x u) - inner ℝ u (hessian f y u) := by
        calc
          inner ℝ ((coeff⁻¹ • hessian f x - hessian f y) u) u
              = coeff⁻¹ * inner ℝ (hessian f x u) u - inner ℝ (hessian f y u) u := by
                  simp [inner_sub_left, inner_smul_left]
          _ = coeff⁻¹ * inner ℝ u (hessian f x u) - inner ℝ u (hessian f y u) := by
                  rw [hxSymm, hySymm]
      rw [hrewrite]
      linarith [hupper u]

/-- Along the segment, the diagonal third-derivative quotient in the
displacement direction is bounded by `Mf`. -/
private lemma segment_diagonal_slice_quotient_le
    {Mf : NNReal} {f : E → ℝ} {x y : E}
    (hthird : ∀ ⦃z : E⦄ (_hz : z ∈ segment ℝ x y) (u : E),
      |thirdDirectionalDerivative f z u| ≤
        2 * (Mf : ℝ) * ‖u‖[f; z] ^ (3 : ℕ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |thirdDirectionalDerivative f (x + t • (y - x)) (y - x)| /
        (2 * ‖y - x‖[f; x + t • (y - x)] ^ (3 : ℕ)) ≤
      (Mf : ℝ) := by
  let z : E := x + t • (y - x)
  have hz_segment : z ∈ segment ℝ x y := by
    simpa [z, AffineMap.lineMap_apply_module', add_comm] using lineMap_mem_segment ℝ x y ht
  have hbound :
      |thirdDirectionalDerivative f z (y - x)| ≤
        2 * (Mf : ℝ) * ‖y - x‖[f; z] ^ (3 : ℕ) :=
    hthird hz_segment (y - x)
  by_cases hnorm : ‖y - x‖[f; z] = 0
  · -- If the local norm vanishes, the diagonal cubic bound already forces the numerator to vanish.
    have hnum_nonpos : |thirdDirectionalDerivative f z (y - x)| ≤ 0 := by
      simpa [hnorm] using hbound
    have hnum_eq_zero : |thirdDirectionalDerivative f z (y - x)| = 0 :=
      le_antisymm hnum_nonpos (abs_nonneg _)
    simp [z, hnorm, hnum_eq_zero]
  · -- Otherwise divide the diagonal cubic estimate by the positive denominator.
    have hnorm_pos : 0 < ‖y - x‖[f; z] := by
      exact lt_of_le_of_ne (hessianLocalNorm_nonneg f z (y - x)) (Ne.symm hnorm)
    have hden_pos : 0 < 2 * ‖y - x‖[f; z] ^ (3 : ℕ) := by
      positivity
    refine (div_le_iff₀ hden_pos).2 ?_
    simpa [z, mul_assoc, mul_left_comm, mul_comm] using hbound

/-- The scalarized Hessian quadratic form
`t ↦ inner ℝ v (hessian f (x + t • (y - x)) v)` differentiates to the mixed Hessian-direction
pairing. -/
private lemma segment_scalarized_hessian_hasDerivAt
    {f : E → ℝ} {x y v : E}
    {z : ℝ → E} (hz : z = fun t ↦ x + t • (y - x))
    {t : ℝ}
    (hcontAt : ContDiffAt ℝ 3 f (z t)) :
    HasDerivAt (fun s : ℝ ↦ inner ℝ v (hessian f (z s) v))
      (inner ℝ v ((fderiv ℝ (hessian f) (z t) (y - x)) v)) t := by
  have hzLine : HasDerivAt z (y - x) t := by
    -- Specialize the affine-line derivative to the segment parameterization.
    subst hz
    have hline : (fun s : ℝ ↦ x + s • (y - x)) = AffineMap.lineMap x y := by
      funext s
      rw [AffineMap.lineMap_apply_module', add_comm]
    rw [hline]
    exact AffineMap.hasDerivAt_lineMap
  have hhessianDeriv :
      HasFDerivAt (hessian f) (fderiv ℝ (hessian f) (z t)) (z t) :=
    hessian_hasFDerivAt_of_contDiffAt hcontAt
  have happly :
      HasDerivAt (fun s : ℝ ↦ hessian f (z s) v)
        ((fderiv ℝ (hessian f) (z t) (y - x)) v) t := by
    -- Differentiate the Hessian map along the segment and then evaluate it on `v`.
    have happlyF :
        HasFDerivAt (fun w : E ↦ hessian f w v)
          ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (hessian f) (z t))) (z t) := by
      exact (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp (z t) hhessianDeriv
    exact happlyF.comp_hasDerivAt t hzLine
  -- Postcompose with the linear functional `w ↦ inner ℝ v w`.
  have hinnerF :
      HasFDerivAt (fun w : E ↦ inner ℝ v w) ((innerSL ℝ) v) (hessian f (z t) v) := by
    simpa using ((innerSL ℝ) v).hasFDerivAt
  exact hinnerF.comp_hasDerivAt t happly

/-- The Hessian pairing obeys the local-norm Cauchy-Schwarz
inequality after rewriting the positive quadratic form through `‖·‖[f; z]`. -/
private lemma hessianPairing_sq_le_localNorm
    {f : E → ℝ} {z d v : E} (hzPos : (hessian f z).IsPositive) :
    (inner ℝ d (hessian f z v)) ^ (2 : ℕ) ≤
      ‖d‖[f; z] ^ (2 : ℕ) * ‖v‖[f; z] ^ (2 : ℕ) := by
  let B : LinearMap.BilinForm ℝ E := hessianBilinAt f z
  have hB_nonneg : ∀ a : E, 0 ≤ B a a := by
    intro a
    exact hzPos.inner_nonneg_left a
  have hB_symm : LinearMap.IsSymm B := by
    rw [← LinearMap.BilinForm.isSymm_iff]
    refine ⟨fun a b ↦ ?_⟩
    exact (hzPos.isSymmetric a b).trans (real_inner_comm _ _)
  have hsq := B.apply_sq_le_of_symm hB_nonneg hB_symm d v
  change inner ℝ (hessian f z d) v ^ 2 ≤
    inner ℝ (hessian f z d) d * inner ℝ (hessian f z v) v at hsq
  have hsym (a b : E) : inner ℝ (hessian f z a) b = inner ℝ a (hessian f z b) :=
    hzPos.isSymmetric a b
  rw [hsym d v, hsym d d, hsym v v] at hsq
  simpa only [sq_hessianLocalNorm_eq_inner_of_nonneg (hzPos.inner_nonneg_right d),
    sq_hessianLocalNorm_eq_inner_of_nonneg (hzPos.inner_nonneg_right v)] using hsq

/-- Evaluating the pointwise scalar pairing inequality produces the
scalar differential inequality for the Hessian quadratic form along the segment. -/
private lemma segment_scalarized_hessian_deriv_bounds
    {Mf : NNReal} {f : E → ℝ} {x y : E}
    {z : ℝ → E} (hz : z = fun t ↦ x + t • (y - x))
    (hcont : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ContDiffAt ℝ 3 f (z t))
    (hpsd : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → (hessian f (z t)).IsPositive)
    (hthird : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ u : E,
      |thirdDirectionalDerivative f (z t) u| ≤
        2 * (Mf : ℝ) * ‖u‖[f; z t] ^ (3 : ℕ)) :
    ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ v : E,
      let ψ : ℝ → ℝ := fun s ↦ inner ℝ v (hessian f (z s) v);
      -2 * (Mf : ℝ) * ‖y - x‖[f; z t] * ψ t ≤ deriv ψ t ∧
        deriv ψ t ≤ 2 * (Mf : ℝ) * ‖y - x‖[f; z t] * ψ t := by
  intro t ht v
  let ψ : ℝ → ℝ := fun s ↦ inner ℝ v (hessian f (z s) v)
  let c : ℝ := 2 * (Mf : ℝ) * ‖y - x‖[f; z t]
  have hpsi_derivAt :
      HasDerivAt ψ (inner ℝ v ((fderiv ℝ (hessian f) (z t) (y - x)) v)) t := by
    -- Differentiate the scalarized Hessian quadratic form along the affine segment.
    simpa [ψ] using
      segment_scalarized_hessian_hasDerivAt
        (f := f) (x := x) (y := y) (v := v) (z := z) hz (hcont ht)
  have hpsi_deriv :
      deriv ψ t = inner ℝ v ((fderiv ℝ (hessian f) (z t) (y - x)) v) := by
    exact hpsi_derivAt.deriv
  have hpair_bound :
      |inner ℝ v ((fderiv ℝ (hessian f) (z t) (y - x)) v)| ≤ c * ψ t := by
    refine mixed_hessian_pairing_bound_of_third_deriv_bound (hcont ht) (hpsd ht) ?_ (y - x) v
    intro u
    simpa only [ReasLib.thirdDirectionalFDeriv, thirdDirectionalDerivative_eq_iteratedFDeriv
      (hcont ht)] using hthird ht u
  have habs_deriv :
      |deriv ψ t| ≤ c * ψ t := by
    simpa [hpsi_deriv] using hpair_bound
  rcases abs_le.mp habs_deriv with ⟨hlower, hupper⟩
  constructor
  · -- Unpack the absolute-value estimate into the lower scalar differential inequality.
    simpa [c, ψ, mul_assoc] using hlower
  · -- The upper scalar differential inequality is the other half of the same absolute-value bound.
    simpa [c, ψ, mul_assoc] using hupper

/-- The reciprocal local norm decreases by at most the self-concordance constant times the length of a positive prefix. -/
private lemma segmentReciprocalLocalNorm_prefixLowerBound
    {dom : Set E} {Mf : NNReal} {f : E → ℝ} {x y : E}
    (hdom_open : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    (hsegment : segment ℝ x y ⊆ dom)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hprefix : ∀ u ∈ Set.Icc (0 : ℝ) s, 0 < ‖y - x‖[f; x + u • (y - x)])
    (hbound :
      ∀ {u : ℝ}, u ∈ Set.Icc (0 : ℝ) s →
        |thirdDirectionalDerivative f (x + u • (y - x)) (y - x)| /
            (2 * ‖y - x‖[f; x + u • (y - x)] ^ (3 : ℕ)) ≤
          (Mf : ℝ)) :
    (1 / ‖y - x‖[f; x]) - (Mf : ℝ) * s ≤
      (‖y - x‖[f; x + s • (y - x)])⁻¹ := by
  let d : E := y - x
  let D : Set ℝ := Set.Icc (0 : ℝ) s
  let g : ℝ → ℝ := directionalSlice (fun z : E ↦ (‖d‖[f; z])⁻¹) x d
  have hsubset_slice : D ⊆ associatedUnivariateFunctionDomain dom f x d := by
    intro u hu
    have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hs.2⟩
    refine (mem_associatedUnivariateFunctionDomain_iff dom f x d u).2 ?_
    constructor
    · exact hsegment (by simpa [d, AffineMap.lineMap_apply_module', add_comm] using lineMap_mem_segment ℝ x y hu01)
    · simpa [D, d] using hprefix u hu
  have hderivWithin :
      ∀ t ∈ D,
        HasDerivWithinAt g
          (-(thirdDirectionalDerivative f (x + t • d) d /
              (2 * ‖d‖[f; x + t • d] ^ (3 : ℕ))))
          D
          t := by
    intro t ht
    have ht_slice : t ∈ associatedUnivariateFunctionDomain dom f x d := hsubset_slice ht
    -- Restrict the reciprocal-slice derivative formula to the current positive prefix.
    simpa [g, one_div] using
      (associatedUnivariateFunction_hasDerivWithinAt
        (dom := dom) (f := f) (x := x) (h := d) hdom_open hcont ht_slice).mono hsubset_slice
  have hderivInterior :
      ∀ t ∈ interior D,
        HasDerivWithinAt g
          (-(thirdDirectionalDerivative f (x + t • d) d /
              (2 * ‖d‖[f; x + t • d] ^ (3 : ℕ))))
          (interior D)
          t := by
    intro t ht
    -- On interior points we may shrink the derivative set further to `interior D`.
    exact (hderivWithin t (interior_subset ht)).mono interior_subset
  have hcontOn : ContinuousOn g D := by
    intro t ht
    -- Every point of the positive prefix inherits continuity from the derivative formula there.
    exact (hderivWithin t ht).continuousWithinAt
  have hdiffOn : DifferentiableOn ℝ g (interior D) := by
    intro t ht
    -- The restricted derivative formula also supplies differentiability on the interval interior.
    exact (hderivInterior t ht).differentiableWithinAt
  have hderiv_ge : ∀ t ∈ interior D, -(Mf : ℝ) ≤ deriv g t := by
    intro t ht
    rw [deriv_eqOn isOpen_interior hderivInterior ht]
    have hden_pos : 0 < 2 * ‖d‖[f; x + t • d] ^ (3 : ℕ) := by
      have htD : t ∈ D := interior_subset ht
      have hnorm_pos : 0 < ‖d‖[f; x + t • d] := by
        simpa [D, d] using hprefix t htD
      positivity
    have hq :
        |thirdDirectionalDerivative f (x + t • d) d| /
            (2 * ‖d‖[f; x + t • d] ^ (3 : ℕ)) ≤
          (Mf : ℝ) :=
      hbound (interior_subset ht)
    have hq' :
        |thirdDirectionalDerivative f (x + t • d) d /
            (2 * ‖d‖[f; x + t • d] ^ (3 : ℕ))| ≤
          (Mf : ℝ) := by
      simpa [abs_div, abs_of_pos hden_pos, abs_abs] using hq
    -- The absolute quotient bound yields the affine lower derivative bound for the reciprocal
    -- local norm.
    linarith [(abs_le.mp hq').2]
  have hgrowth :
      (-(Mf : ℝ)) * (s - 0) ≤ g s - g 0 := by
    exact
      (convex_Icc (0 : ℝ) s).mul_sub_le_image_sub_of_le_deriv
        hcontOn hdiffOn hderiv_ge 0 (by simpa [D] using hs.1) s
        (by simpa [D] using show s ∈ Set.Icc (0 : ℝ) s from ⟨hs.1, le_rfl⟩) hs.1
  simp only [g, directionalSlice, d, zero_smul, add_zero, sub_zero] at hgrowth
  rw [one_div]
  linarith

/-- The affine comparison factor is positive throughout the unit interval. -/
private lemma segment_weight_factor_pos
    {Mf : NNReal} {f : E → ℝ} {x y : E}
    (hr_lt : ‖y - x‖[f; x] < 1 / (Mf : ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - t * ((Mf : ℝ) * ‖y - x‖[f; x]) := by
  -- The endpoint Dikin factor controls every intermediate factor because `t ∈ [0, 1]`.
  have hMf_nonneg : 0 ≤ (Mf : ℝ) := Mf.2
  have hr_nonneg : 0 ≤ ‖y - x‖[f; x] := hessianLocalNorm_nonneg f x (y - x)
  have ha_nonneg : 0 ≤ (Mf : ℝ) * ‖y - x‖[f; x] := mul_nonneg hMf_nonneg hr_nonneg
  have ha_lt_one : (Mf : ℝ) * ‖y - x‖[f; x] < 1 := by
    by_cases hMf_zero : (Mf : ℝ) = 0
    · norm_num [hMf_zero]
    · have hMf_pos : 0 < (Mf : ℝ) := by
        exact lt_of_le_of_ne hMf_nonneg (by simpa [eq_comm] using hMf_zero)
      have hmul : ‖y - x‖[f; x] * (Mf : ℝ) < 1 := by
        exact (lt_div_iff₀ hMf_pos).1 hr_lt
      simpa [mul_comm] using hmul
  have hta_le_a : t * ((Mf : ℝ) * ‖y - x‖[f; x]) ≤ (Mf : ℝ) * ‖y - x‖[f; x] := by
    simpa using mul_le_mul_of_nonneg_right ht.2 ha_nonneg
  linarith

/-- The displacement local norm varies continuously along the affine
segment `t ↦ x + t • (y - x)`. -/
private lemma segmentDisplacementLocalNorm_continuousOn
    {f : E → ℝ} {x y : E}
    {z : ℝ → E} (hz : z = fun t ↦ x + t • (y - x))
    (hcont : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ContDiffAt ℝ 3 f (z t)) :
    ContinuousOn (fun t ↦ ‖y - x‖[f; z t]) (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  let d : E := y - x
  let ψ : ℝ → ℝ := fun s ↦ inner ℝ d (hessian f (z s) d)
  have hψ_contAt : ContinuousAt ψ t := by
    -- Differentiate the scalarized Hessian quadratic form first, then retain continuity.
    exact
      (segment_scalarized_hessian_hasDerivAt
        (f := f) (x := x) (y := y) (v := d) (z := z) hz (hcont ht)).continuousAt
  -- The local norm is the square root of that quadratic form, so continuity follows by
  -- composition with `Real.sqrt`.
  simpa only [ψ, d, hessianLocalNorm_def, Function.comp_apply, Function.comp_def] using
    (Real.continuous_sqrt.continuousAt.comp hψ_contAt).continuousWithinAt

/-- The reciprocal local norm admits the same affine lower transport
bound on any positive subsegment, not only on prefixes starting at `t = 0`. -/
private lemma segmentReciprocalLocalNorm_lowerBound_between
    {dom : Set E} {Mf : NNReal} {f : E → ℝ} {x y : E}
    (hdom_open : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    (hsegment : segment ℝ x y ⊆ dom)
    (hpsd : ∀ ⦃z : E⦄, z ∈ segment ℝ x y → (hessian f z).IsPositive)
    (hthird : ∀ ⦃z : E⦄ (_hz : z ∈ segment ℝ x y) (u : E),
      |thirdDirectionalDerivative f z u| ≤
        2 * (Mf : ℝ) * ‖u‖[f; z] ^ (3 : ℕ))
    {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hst : s ≤ t)
    (hpos : ∀ u ∈ Set.Icc s t, 0 < ‖y - x‖[f; x + u • (y - x)]) :
    (‖y - x‖[f; x + s • (y - x)])⁻¹ - (Mf : ℝ) * (t - s) ≤
      (‖y - x‖[f; x + t • (y - x)])⁻¹ := by
  let d := y - x
  let g := directionalSlice (fun z : E ↦ 1 / ‖d‖[f; z]) x d
  have hsub : Set.Icc s t ⊆ associatedUnivariateFunctionDomain dom f x d := by
    intro u hu
    have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    exact ⟨hsegment (by simpa [d, AffineMap.lineMap_apply_module', add_comm] using
      lineMap_mem_segment ℝ x y hu01), hpos u hu⟩
  have hd u (hu : u ∈ Set.Icc s t) :=
    (associatedUnivariateFunction_hasDerivWithinAt hdom_open hcont (hsub hu)).mono hsub
  have hdiff u (hu : u ∈ interior (Set.Icc s t)) :=
    (hd u (interior_subset hu)).hasDerivAt (mem_interior_iff_mem_nhds.mp hu)
  have hge : ∀ u ∈ interior (Set.Icc s t), -(Mf : ℝ) ≤ deriv g u := by
    intro u hu
    rw [(hdiff u hu).deriv]
    have hu' := interior_subset hu
    have hnorm := hpos u hu'
    have hb := segment_diagonal_slice_quotient_le hthird
      (show u ∈ Set.Icc (0 : ℝ) 1 from ⟨hs.1.trans hu'.1, hu'.2.trans ht.2⟩)
    have hden : 0 < 2 * ‖d‖[f; x + u • d] ^ (3 : ℕ) := by dsimp [d]; positivity
    apply neg_le_neg
    apply le_trans (le_abs_self _)
    simpa only [abs_div, abs_of_pos hden] using hb
  have hg := (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv
    (f := g) (fun u hu ↦ (hd u hu).continuousWithinAt)
    (fun u hu ↦ (hdiff u hu).differentiableAt.differentiableWithinAt)
    hge s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩ hst
  simp only [g, directionalSlice, d, one_div] at hg
  linarith

/-- Once the weighted scalarized Hessian slices are monotone on
`[0,1]`, evaluating them at `0` and `1` gives the endpoint quadratic-form bounds. -/
private lemma scalarized_hessian_endpoint_bounds_of_weighted_monotonicity
    {a : ℝ} {ψ : ℝ → ℝ}
    (ha_pos : 0 < 1 - a)
    (hmono : MonotoneOn (fun t : ℝ ↦ ψ t / (1 - t * a) ^ (2 : ℕ)) (Set.Icc (0 : ℝ) 1))
    (hanti : AntitoneOn (fun t : ℝ ↦ (1 - t * a) ^ (2 : ℕ) * ψ t) (Set.Icc (0 : ℝ) 1)) :
    ((1 - a) ^ (2 : ℕ)) * ψ 0 ≤ ψ 1 ∧
      ψ 1 ≤ ((1 - a) ^ (2 : ℕ))⁻¹ * ψ 0 := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hmono_eval := hmono (by simp) (by simp) h01
  have hanti_eval := hanti (by simp) (by simp) h01
  constructor
  · -- Compare the increasing weighted reciprocal at the two endpoints.
    have hrewrite :
        ψ 0 ≤ ψ 1 / (1 - a) ^ (2 : ℕ) := by
      simpa using hmono_eval
    have hfactor_pos : 0 < (1 - a) ^ (2 : ℕ) := by positivity
    simpa [mul_comm] using (le_div_iff₀ hfactor_pos).mp hrewrite
  · -- Compare the decreasing weighted direct quantity at the two endpoints.
    have hrewrite :
        (1 - a) ^ (2 : ℕ) * ψ 1 ≤ ψ 0 := by
      simpa using hanti_eval
    have hmul : ψ 1 * (1 - a) ^ (2 : ℕ) ≤ ψ 0 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hrewrite
    simpa [div_eq_mul_inv, mul_comm] using
      (le_div_iff₀ (show 0 < (1 - a) ^ (2 : ℕ) by positivity)).2 hmul

/-- The two-point reciprocal transport inequality globalizes to the
full segment-local norm bound against the exact comparison factor. -/
private lemma segmentDisplacementLocalNorm_transportBound
    {Mf : NNReal} {f : E → ℝ} {x y : E} {z : ℝ → E}
    (hz : z = fun t ↦ x + t • (y - x))
    (hr_lt : ‖y - x‖[f; x] < 1 / (Mf : ℝ))
    (hη_cont : ContinuousOn (fun t ↦ ‖y - x‖[f; z t]) (Set.Icc (0 : ℝ) 1))
    (hrecip_between :
      ∀ {s t : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → s ≤ t →
        (∀ u ∈ Set.Icc s t, 0 < ‖y - x‖[f; z u]) →
          (‖y - x‖[f; z s])⁻¹ - (Mf : ℝ) * (t - s) ≤
            (‖y - x‖[f; z t])⁻¹) :
    ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      ‖y - x‖[f; z t] ≤
        ‖y - x‖[f; x] / (1 - t * ((Mf : ℝ) * ‖y - x‖[f; x])) := by
  let η : ℝ → ℝ := fun s ↦ ‖y - x‖[f; z s]
  let r : ℝ := ‖y - x‖[f; x]
  let q : ℝ → ℝ := fun s ↦ 1 - s * ((Mf : ℝ) * r)
  let b : ℝ → ℝ := fun s ↦ r / q s
  have hη_nonneg : ∀ s : ℝ, 0 ≤ η s := by
    intro s
    exact hessianLocalNorm_nonneg f (z s) (y - x)
  have hη0 : η 0 = r := by
    subst hz
    simp [η, r]
  have hq_pos : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → 0 < q s := by
    intro s hs
    simpa [q, r] using segment_weight_factor_pos (Mf := Mf) (f := f) (x := x) (y := y) hr_lt hs
  have hq_cont : Continuous q := by
    exact continuous_const.sub (continuous_id.mul continuous_const)
  have hb_cont : ContinuousOn b (Set.Icc (0 : ℝ) 1) := by
    intro s hs
    -- the exact comparison profile is continuous because the affine denominator
    -- stays strictly positive on the whole segment.
    exact
      (continuous_const.continuousAt.div hq_cont.continuousAt
        (by simpa [q] using (hq_pos hs).ne')).continuousWithinAt
  have hF_cont : ContinuousOn (fun s ↦ η s - b s) (Set.Icc (0 : ℝ) 1) := hη_cont.sub hb_cont
  have hη_sub : Continuous fun u : Set.Icc (0 : ℝ) 1 ↦ η u := by
    exact (continuousOn_iff_continuous_domRestrict.mp hη_cont)
  have hb_sub : Continuous fun u : Set.Icc (0 : ℝ) 1 ↦ b u := by
    exact (continuousOn_iff_continuous_domRestrict.mp hb_cont)
  intro t ht
  by_cases hr0 : r = 0
  · -- when the base local norm is zero, the last zero before `t` would force a
    -- contradiction with the reciprocal lower-transport inequality unless the whole segment norm
    -- stays zero up to `t`.
    by_cases hηt0 : η t = 0
    · change η t ≤ r / q t
      rw [hr0, hηt0, zero_div]
    have hηt_pos : 0 < η t := lt_of_le_of_ne (hη_nonneg t) (by simpa [eq_comm] using hηt0)
    let Z : Set (Set.Icc (0 : ℝ) 1) := {u | (u : ℝ) ≤ t ∧ η u = 0}
    have hZ_closed : IsClosed Z := by
      -- the zero set on the compact interval is closed, so it has a greatest
      -- element before the positive endpoint witness.
      simpa [Z, ofPred_and] using
        (isClosed_le continuous_subtype_val continuous_const).inter
          (isClosed_eq hη_sub continuous_const)
    have hZ_nonempty : Z.Nonempty := by
      refine ⟨⟨0, by simp⟩, ?_⟩
      simpa [Z, hη0, hr0] using ht.1
    obtain ⟨τsub, hτgreatest⟩ :=
      (isCompact_univ.of_isClosed_subset hZ_closed (Set.subset_univ Z)).exists_isGreatest
        hZ_nonempty
    have hτmem : τsub ∈ Z := hτgreatest.1
    have hτmax : ∀ {u : Set.Icc (0 : ℝ) 1}, u ∈ Z → u ≤ τsub := by
      intro u hu
      exact hτgreatest.2 hu
    have hτIcc : (τsub : ℝ) ∈ Set.Icc (0 : ℝ) 1 := τsub.2
    have hτ_le_t : (τsub : ℝ) ≤ t := hτmem.1
    have hητ_zero : η τsub = 0 := hτmem.2
    have hτ_lt_t : (τsub : ℝ) < t := by
      by_contra hnot
      have ht_le_τ : t ≤ τsub := not_lt.mp hnot
      have ht_eq_τ : t = τsub := le_antisymm ht_le_τ hτ_le_t
      exact hηt0 (by simpa [ht_eq_τ] using hητ_zero)
    let A : ℝ := (η t)⁻¹ + (Mf : ℝ) * (t - τsub) + 1
    have hA_pos : 0 < A := by
      have hMf_nonneg : 0 ≤ (Mf : ℝ) := Mf.2
      have h_inv_pos : 0 < (η t)⁻¹ := inv_pos.mpr hηt_pos
      dsimp [A]
      linarith [mul_nonneg hMf_nonneg (sub_nonneg.mpr hτ_le_t)]
    let κ : ℝ := min (η t / 2) (1 / A)
    have hκ_pos : 0 < κ := by
      refine lt_min ?_ ?_
      · nlinarith
      · exact one_div_pos.mpr hA_pos
    have hκ_lt_ηt : κ < η t := by
      have hhalf_lt : η t / 2 < η t := by nlinarith
      exact lt_of_le_of_lt (min_le_left _ _) hhalf_lt
    have hη_cont_τt : ContinuousOn η (Set.Icc (τsub : ℝ) t) := by
      exact hη_cont.mono fun s hs ↦ ⟨le_trans hτIcc.1 hs.1, le_trans hs.2 ht.2⟩
    have hκ_mem : κ ∈ Set.Icc (η τsub) (η t) := by
      rw [hητ_zero]
      exact ⟨hκ_pos.le, hκ_lt_ηt.le⟩
    obtain ⟨u, huIccτt, huη⟩ :=
      intermediate_value_Icc hτ_le_t hη_cont_τt hκ_mem
    have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := by
      exact ⟨le_trans hτIcc.1 huIccτt.1, le_trans huIccτt.2 ht.2⟩
    have hτ_lt_u : (τsub : ℝ) < u := by
      have hu_ne : u ≠ τsub := by
        intro hu_eq
        exact hκ_pos.ne' <| by simpa [hu_eq, hητ_zero] using huη.symm
      exact lt_of_le_of_ne huIccτt.1 hu_ne.symm
    have hpos_ut : ∀ s ∈ Set.Icc u t, 0 < η s := by
      intro s hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := by
        exact ⟨le_trans huIcc.1 hs.1, le_trans hs.2 ht.2⟩
      have hs_nonzero : η s ≠ 0 := by
        intro hs_zero
        have hsZ : (⟨s, hsIcc⟩ : Set.Icc (0 : ℝ) 1) ∈ Z := by
          exact ⟨hs.2, hs_zero⟩
        have hs_le_τ : s ≤ τsub := hτmax hsZ
        exact not_le_of_gt (lt_of_lt_of_le hτ_lt_u hs.1) hs_le_τ
      exact lt_of_le_of_ne (hη_nonneg s) hs_nonzero.symm
    have hrecip : (η u)⁻¹ - (Mf : ℝ) * (t - u) ≤ (η t)⁻¹ := by
      simpa [η] using hrecip_between huIcc ht huIccτt.2 hpos_ut
    have hκ_le_inv : κ ≤ 1 / A := min_le_right _ _
    have hA_le_κinv : A ≤ κ⁻¹ := by
      have htmp : (1 / A)⁻¹ ≤ κ⁻¹ :=
        (inv_le_inv₀ (one_div_pos.mpr hA_pos) hκ_pos).2 hκ_le_inv
      simpa [A, one_div, inv_inv] using htmp
    have : False := by
      rw [huη] at hrecip
      have hA_strict : (η t)⁻¹ + (Mf : ℝ) * (t - u) < A := by
        have hle := mul_le_mul_of_nonneg_left (sub_le_sub_left hτ_lt_u.le t) (show 0 ≤ (Mf : ℝ) from Mf.2)
        exact lt_of_le_of_lt (add_le_add_right hle _) (lt_add_one _)
      linarith [hA_le_κinv, hA_strict]
    exact False.elim this
  · have hr_pos : 0 < r := by
      have hr_nonneg : 0 ≤ r := by simpa [hη0] using hη_nonneg 0
      exact lt_of_le_of_ne hr_nonneg (by simpa [eq_comm] using hr0)
    by_cases hbad : b t < η t
    · -- if the comparison fails first at `t`, take the greatest equality point
      -- before `t`; the two-point reciprocal bridge then propagates the comparison past that
      -- boundary, contradicting the strict failure at a midpoint.
      let C : Set (Set.Icc (0 : ℝ) 1) := {u | (u : ℝ) ≤ t ∧ η u = b u}
      have hC_closed : IsClosed C := by
        simpa [C, ofPred_and] using
          (isClosed_le continuous_subtype_val continuous_const).inter
            (isClosed_eq hη_sub hb_sub)
      have hC_nonempty : C.Nonempty := by
        refine ⟨⟨0, by simp⟩, ?_⟩
        simpa [C, hη0, b, q] using ht.1
      obtain ⟨τsub, hτgreatest⟩ :=
        (isCompact_univ.of_isClosed_subset hC_closed (Set.subset_univ C)).exists_isGreatest
          hC_nonempty
      have hτmem : τsub ∈ C := hτgreatest.1
      have hτmax : ∀ {u : Set.Icc (0 : ℝ) 1}, u ∈ C → u ≤ τsub := by
        intro u hu
        exact hτgreatest.2 hu
      have hτIcc : (τsub : ℝ) ∈ Set.Icc (0 : ℝ) 1 := τsub.2
      have hτ_le_t : (τsub : ℝ) ≤ t := hτmem.1
      have hτ_eq : η τsub = b τsub := hτmem.2
      have hτ_lt_t : (τsub : ℝ) < t := by
        by_contra hnot
        have ht_le_τ : t ≤ τsub := not_lt.mp hnot
        have ht_eq_τ : t = τsub := le_antisymm ht_le_τ hτ_le_t
        have ht_eq_bound : η t = b t := by
          simpa [ht_eq_τ] using hτ_eq
        exact (not_lt_of_ge ht_eq_bound.le hbad).elim
      have hafter :
          ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → (τsub : ℝ) < s → s ≤ t → b s < η s := by
        intro s hs hτs hst
        by_contra hs_bad
        have hs_le : η s ≤ b s := le_of_not_gt hs_bad
        by_cases hs_eq : η s = b s
        · have hsC : (⟨s, hs⟩ : Set.Icc (0 : ℝ) 1) ∈ C := by
            exact ⟨hst, hs_eq⟩
          have hs_le_τ : s ≤ τsub := hτmax hsC
          exact not_le_of_gt hτs hs_le_τ
        · have hFs_neg : η s - b s < 0 := by
            have hs_lt : η s < b s := lt_of_le_of_ne hs_le (by simpa [eq_comm] using hs_eq)
            linarith
          have hFt_pos : 0 < η t - b t := by linarith
          have hF_cont_st : ContinuousOn (fun u ↦ η u - b u) (Set.Icc s t) := by
            exact hF_cont.mono fun u hu ↦ ⟨le_trans hs.1 hu.1, le_trans hu.2 ht.2⟩
          have hzero_mem : (0 : ℝ) ∈ Set.Icc ((η s - b s)) (η t - b t) := by
            constructor <;> linarith
          obtain ⟨u, huIccst, hu_zero⟩ :=
            intermediate_value_Icc hst hF_cont_st hzero_mem
          have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := by
            exact ⟨le_trans hs.1 huIccst.1, le_trans huIccst.2 ht.2⟩
          have huC : (⟨u, huIcc⟩ : Set.Icc (0 : ℝ) 1) ∈ C := by
            exact ⟨huIccst.2, sub_eq_zero.mp hu_zero⟩
          have hu_le_τ : u ≤ τsub := hτmax huC
          exact not_le_of_gt (lt_of_lt_of_le hτs huIccst.1) hu_le_τ
      let u : ℝ := ((τsub : ℝ) + t) / 2
      have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := by
        constructor <;> dsimp [u] <;> linarith [hτIcc.1, hτIcc.2, ht.1, ht.2, hτ_le_t]
      have hτ_le_u : (τsub : ℝ) ≤ u := by
        dsimp [u]
        linarith
      have hu_le_t : u ≤ t := by
        dsimp [u]
        linarith
      have hτ_lt_u : (τsub : ℝ) < u := by
        dsimp [u]
        linarith
      have hu_bad : b u < η u := hafter huIcc hτ_lt_u hu_le_t
      have hpos_τu : ∀ s ∈ Set.Icc (τsub : ℝ) u, 0 < η s := by
        intro s hs
        have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := by
          exact ⟨le_trans hτIcc.1 hs.1, le_trans hs.2 huIcc.2⟩
        rcases eq_or_lt_of_le hs.1 with rfl | hτs
        · rw [hτ_eq]
          dsimp [b]
          exact div_pos hr_pos (hq_pos hτIcc)
        · have hs_bad : b s < η s := hafter hsIcc hτs (le_trans hs.2 hu_le_t)
          exact lt_trans (div_pos hr_pos (hq_pos hsIcc)) hs_bad
      have hηu_pos : 0 < η u := hpos_τu u ⟨hτ_le_u, le_rfl⟩
      have hτinv : (η τsub)⁻¹ = q τsub / r := by
        rw [hτ_eq]
        change (r / q τsub)⁻¹ = q τsub / r
        field_simp [hr_pos.ne', (hq_pos hτIcc).ne']
      have hq_rewrite : q τsub / r - (Mf : ℝ) * (u - τsub) = q u / r := by
        field_simp [q, hr_pos.ne']
        ring
      have hupperInv : q u / r ≤ (η u)⁻¹ := by
        have hrecip : (η τsub)⁻¹ - (Mf : ℝ) * (u - τsub) ≤ (η u)⁻¹ :=
          hrecip_between hτIcc huIcc hτ_le_u hpos_τu
        rw [hτinv, hq_rewrite] at hrecip
        exact hrecip
      have hru_inv : (r / q u)⁻¹ = q u / r := by
        field_simp [hr_pos.ne', (hq_pos huIcc).ne']
      have hbound : η u ≤ b u := by
        have hupperInv' : (r / q u)⁻¹ ≤ (η u)⁻¹ := by
          rwa [hru_inv]
        change η u ≤ r / q u
        exact (inv_le_inv₀ (div_pos hr_pos (hq_pos huIcc)) hηu_pos).1 hupperInv'
      exact (not_lt_of_ge hbound hu_bad).elim
    · exact le_of_not_gt hbad

/-- Weighted monotonicity gives both endpoint bounds for each Hessian quadratic form. -/
private lemma weighted_scalarized_hessian_endpoint_bounds
    {Mf : NNReal} {f : E → ℝ} {x y : E}
    {z : ℝ → E} (hz : z = fun t ↦ x + t • (y - x))
    (hfactor_pos : 0 < 1 - (Mf : ℝ) * ‖y - x‖[f; x])
    (hweighted :
      ∀ v : E,
        let ψ : ℝ → ℝ := fun s ↦ inner ℝ v (hessian f (z s) v);
        MonotoneOn
            (fun t ↦ ψ t / (1 - t * ((Mf : ℝ) * ‖y - x‖[f; x])) ^ (2 : ℕ))
            (Set.Icc (0 : ℝ) 1) ∧
          AntitoneOn
            (fun t ↦ (1 - t * ((Mf : ℝ) * ‖y - x‖[f; x])) ^ (2 : ℕ) * ψ t)
            (Set.Icc (0 : ℝ) 1)) :
    let r := ‖y - x‖[f; x]
    (∀ v : E,
      ((1 - (Mf : ℝ) * r) ^ (2 : ℕ)) * inner ℝ v (hessian f x v) ≤
        inner ℝ v (hessian f y v)) ∧
    (∀ v : E,
      inner ℝ v (hessian f y v) ≤
        ((1 - (Mf : ℝ) * r) ^ (2 : ℕ))⁻¹ * inner ℝ v (hessian f x v)) := by
  let r := ‖y - x‖[f; x]
  let a : ℝ := (Mf : ℝ) * r
  have ha_pos : 0 < 1 - a := by
    simpa [a, r] using hfactor_pos
  subst hz
  constructor
  · intro v
    -- Evaluate the increasing weighted reciprocal slice at the segment endpoints.
    rcases hweighted v with ⟨hmono, hanti⟩
    have hbounds :=
      scalarized_hessian_endpoint_bounds_of_weighted_monotonicity
        (a := a)
        (ψ := fun s ↦ inner ℝ v (hessian f (x + s • (y - x)) v))
        ha_pos hmono hanti
    have hz0 : x + (0 : ℝ) • (y - x) = x := by simp
    have hz1 : x + (1 : ℝ) • (y - x) = y := by
      simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    simpa [a, r, hz0, hz1] using hbounds.1
  · intro v
    -- Evaluate the decreasing weighted direct slice at the segment endpoints.
    rcases hweighted v with ⟨hmono, hanti⟩
    have hbounds :=
      scalarized_hessian_endpoint_bounds_of_weighted_monotonicity
        (a := a)
        (ψ := fun s ↦ inner ℝ v (hessian f (x + s • (y - x)) v))
        ha_pos hmono hanti
    have hz0 : x + (0 : ℝ) • (y - x) = x := by simp
    have hz1 : x + (1 : ℝ) • (y - x) = y := by
      simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    simpa [a, r, hz0, hz1] using hbounds.2

/-- Once the displacement local norm is globally controlled by the
exact transport factor on `[0,1]`, the weighted scalarized Hessian slices have the monotonicity
needed for endpoint extraction. -/
private lemma weightedScalarizedHessianMonotonicity_of_transport
    {Mf : NNReal} {f : E → ℝ} {x y : E} {z : ℝ → E}
    (hz : z = fun t ↦ x + t • (y - x))
    (hr_lt : ‖y - x‖[f; x] < 1 / (Mf : ℝ))
    (hcont : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ContDiffAt ℝ 3 f (z t))
    (hpsd : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → (hessian f (z t)).IsPositive)
    (hpsi_deriv_bounds :
      ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ v : E,
        let ψ : ℝ → ℝ := fun s ↦ inner ℝ v (hessian f (z s) v);
        -2 * (Mf : ℝ) * ‖y - x‖[f; z t] * ψ t ≤ deriv ψ t ∧
          deriv ψ t ≤ 2 * (Mf : ℝ) * ‖y - x‖[f; z t] * ψ t)
    (hη_bound :
      ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
        ‖y - x‖[f; z t] ≤
          ‖y - x‖[f; x] / (1 - t * ((Mf : ℝ) * ‖y - x‖[f; x]))) :
    ∀ v : E,
      let ψ : ℝ → ℝ := fun s ↦ inner ℝ v (hessian f (z s) v);
      MonotoneOn
          (fun t ↦ ψ t / (1 - t * ((Mf : ℝ) * ‖y - x‖[f; x])) ^ (2 : ℕ))
          (Set.Icc (0 : ℝ) 1) ∧
        AntitoneOn
          (fun t ↦ (1 - t * ((Mf : ℝ) * ‖y - x‖[f; x])) ^ (2 : ℕ) * ψ t)
          (Set.Icc (0 : ℝ) 1) := by
  intro v
  let ψ : ℝ → ℝ := fun s ↦ inner ℝ v (hessian f (z s) v)
  let a : ℝ := (Mf : ℝ) * ‖y - x‖[f; x]
  let q : ℝ → ℝ := fun t ↦ 1 - t * a
  let gUp : ℝ → ℝ := fun t ↦ ψ t / q t ^ (2 : ℕ)
  let gDown : ℝ → ℝ := fun t ↦ q t ^ (2 : ℕ) * ψ t
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    -- differentiability of the scalarized Hessian slice gives continuity on the
    -- whole closed interval.
    exact
      (segment_scalarized_hessian_hasDerivAt
        (f := f) (x := x) (y := y) (v := v) (z := z) hz (hcont ht)).continuousAt.continuousWithinAt
  have hq_cont : Continuous q := by
    exact continuous_const.sub (continuous_id.mul continuous_const)
  have hgUp_cont : ContinuousOn gUp (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    have hq_pos : 0 < q t := by
      simpa [q, a] using segment_weight_factor_pos (Mf := Mf) (f := f) (x := x) (y := y) hr_lt ht
    -- positivity of the transport factor rules out denominator zeros.
    exact
      (hψ_cont t ht).div ((hq_cont.pow 2).continuousAt.continuousWithinAt)
        (by simpa using hq_pos.ne')
  have hgDown_cont : ContinuousOn gDown (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    -- the direct weighted slice is a product of continuous factors.
    exact ((hq_cont.pow 2).continuousAt.continuousWithinAt).mul (hψ_cont t ht)
  have hmono : MonotoneOn gUp (Set.Icc (0 : ℝ) 1) := by
    refine
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
        (f' := fun t ↦ ((deriv ψ t) * q t + 2 * a * ψ t) / q t ^ (3 : ℕ)) hgUp_cont ?_ ?_
    · intro t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      have hq_derivAt : HasDerivAt q (-a) t := by
        simpa [q, a, sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm,
          mul_assoc] using
          (((hasDerivAt_id t).mul_const a).neg.const_add 1)
      have hψ_derivAt : HasDerivAt ψ (deriv ψ t) t := by
        have hψ_base :=
          segment_scalarized_hessian_hasDerivAt
            (f := f) (x := x) (y := y) (v := v) (z := z) hz (hcont htIcc)
        have hψ_deriv :
            deriv ψ t = inner ℝ v ((fderiv ℝ (hessian f) (z t) (y - x)) v) :=
          hψ_base.deriv
        exact hψ_deriv.symm ▸ hψ_base
      have hq_pos : 0 < q t := by
        simpa [q, a] using
          segment_weight_factor_pos (Mf := Mf) (f := f) (x := x) (y := y) hr_lt htIcc
      have hquot :
          HasDerivAt gUp
            (((deriv ψ t) * q t ^ (2 : ℕ) - ψ t * (2 * q t * (-a))) / (q t ^ (2 : ℕ)) ^ (2 : ℕ))
            t := by
        simpa [gUp, Pi.div_def, Pi.pow_def] using
          hψ_derivAt.div (hq_derivAt.pow 2) (show q t ^ (2 : ℕ) ≠ 0 by positivity)
      -- the quotient-rule coefficient is rewritten into the normalized
      -- `(q * ψ' + 2 a ψ) / q^3` form that matches the differential inequality.
      refine (hquot.congr_deriv ?_).hasDerivWithinAt
      field_simp [hq_pos.ne'] <;> ring
    · intro t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      have hq_pos : 0 < q t := by
        simpa [q, a] using
          segment_weight_factor_pos (Mf := Mf) (f := f) (x := x) (y := y) hr_lt htIcc
      have hψ_nonneg : 0 ≤ ψ t := by
        simpa [ψ] using (hpsd htIcc).inner_nonneg_right v
      rcases hpsi_deriv_bounds htIcc v with ⟨hlower, hupper⟩
      have hη_mul :
          ‖y - x‖[f; z t] * ψ t ≤
            (‖y - x‖[f; x] / q t) * ψ t := by
        exact mul_le_mul_of_nonneg_right (hη_bound htIcc) hψ_nonneg
      have hscale_nonneg : 0 ≤ 2 * (Mf : ℝ) := by positivity
      have hlower' :
          -(2 * (Mf : ℝ) * ((‖y - x‖[f; x] / q t) * ψ t)) ≤ deriv ψ t := by
        have hmul :
            2 * (Mf : ℝ) * (‖y - x‖[f; z t] * ψ t) ≤
              2 * (Mf : ℝ) * ((‖y - x‖[f; x] / q t) * ψ t) :=
          mul_le_mul_of_nonneg_left hη_mul hscale_nonneg
        linarith
      have hmul := mul_le_mul_of_nonneg_right hlower' hq_pos.le
      have hrewrite :
          (-(2 * (Mf : ℝ) * ((‖y - x‖[f; x] / q t) * ψ t))) * q t =
            -(2 * a * ψ t) := by
        have hq_ne : q t ≠ 0 := ne_of_gt hq_pos
        field_simp [a, hq_ne]
        ring
      rw [hrewrite] at hmul
      have hnum_nonneg : 0 ≤ (deriv ψ t) * q t + 2 * a * ψ t := by
        linarith
      have hden_pos : 0 < q t ^ (3 : ℕ) := by positivity
      exact div_nonneg hnum_nonneg hden_pos.le
  have hanti : AntitoneOn gDown (Set.Icc (0 : ℝ) 1) := by
    refine
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
        (f' := fun t ↦ q t * (q t * deriv ψ t - 2 * a * ψ t)) hgDown_cont ?_ ?_
    · intro t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      have hq_derivAt : HasDerivAt q (-a) t := by
        simpa [q, a, sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm,
          mul_assoc] using
          (((hasDerivAt_id t).mul_const a).neg.const_add 1)
      have hψ_derivAt : HasDerivAt ψ (deriv ψ t) t := by
        have hψ_base :=
          segment_scalarized_hessian_hasDerivAt
            (f := f) (x := x) (y := y) (v := v) (z := z) hz (hcont htIcc)
        have hψ_deriv :
            deriv ψ t = inner ℝ v ((fderiv ℝ (hessian f) (z t) (y - x)) v) :=
          hψ_base.deriv
        exact hψ_deriv.symm ▸ hψ_base
      have hprod :
          HasDerivAt gDown ((2 * q t * (-a)) * ψ t + q t ^ (2 : ℕ) * deriv ψ t) t := by
        simpa [gDown, Pi.mul_def, Pi.pow_def] using (hq_derivAt.pow 2).mul hψ_derivAt
      -- the product-rule coefficient factors as `q * (q * ψ' - 2 a ψ)`.
      refine (hprod.congr_deriv ?_).hasDerivWithinAt
      ring
    · intro t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      have hq_pos : 0 < q t := by
        simpa [q, a] using segment_weight_factor_pos (Mf := Mf) (f := f) (x := x) (y := y) hr_lt htIcc
      have hψ_nonneg : 0 ≤ ψ t := by
        simpa [ψ] using (hpsd htIcc).inner_nonneg_right v
      rcases hpsi_deriv_bounds htIcc v with ⟨hlower, hupper⟩
      have hη_mul :
          ‖y - x‖[f; z t] * ψ t ≤
            (‖y - x‖[f; x] / q t) * ψ t := by
        exact mul_le_mul_of_nonneg_right (hη_bound htIcc) hψ_nonneg
      have hscale_nonneg : 0 ≤ 2 * (Mf : ℝ) := by positivity
      have hupper' :
          deriv ψ t ≤ 2 * (Mf : ℝ) * ((‖y - x‖[f; x] / q t) * ψ t) := by
        have hmul :
            2 * (Mf : ℝ) * (‖y - x‖[f; z t] * ψ t) ≤
              2 * (Mf : ℝ) * ((‖y - x‖[f; x] / q t) * ψ t) :=
          mul_le_mul_of_nonneg_left hη_mul hscale_nonneg
        exact le_trans (by simpa [mul_assoc] using hupper) hmul
      have hmul := mul_le_mul_of_nonneg_right hupper' hq_pos.le
      have hrewrite :
          (2 * (Mf : ℝ) * ((‖y - x‖[f; x] / q t) * ψ t)) * q t =
            2 * a * ψ t := by
        have hq_ne : q t ≠ 0 := ne_of_gt hq_pos
        field_simp [a, hq_ne]
        ring
      rw [hrewrite] at hmul
      have hinner_nonpos : q t * deriv ψ t - 2 * a * ψ t ≤ 0 := by
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos hq_pos.le hinner_nonpos
  -- the derivative-sign lemmas now feed directly into the endpoint extractor.
  exact ⟨by simpa [gUp, q, ψ] using hmono, by simpa [gDown, q, ψ] using hanti⟩

/-- The segment ODE argument yields the endpoint quadratic-form bounds
for every test direction. -/
private lemma scalarized_hessian_quadratic_bounds_along_segment
    {dom : Set E} {Mf : NNReal} {f : E → ℝ} {x y : E}
    (hdom_open : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    (hsegment : segment ℝ x y ⊆ dom)
    (hpsd : ∀ ⦃z : E⦄, z ∈ segment ℝ x y → (hessian f z).IsPositive)
    (hthird : ∀ ⦃z : E⦄ (_hz : z ∈ segment ℝ x y) (u : E),
      |thirdDirectionalDerivative f z u| ≤
        2 * (Mf : ℝ) * ‖u‖[f; z] ^ (3 : ℕ))
    (hy : y ∈ W⁰[f; x](1 / (Mf : ℝ))) :
    let r := ‖y - x‖[f; x]
    (∀ v : E,
      ((1 - (Mf : ℝ) * r) ^ (2 : ℕ)) * inner ℝ v (hessian f x v) ≤
        inner ℝ v (hessian f y v)) ∧
    (∀ v : E,
      inner ℝ v (hessian f y v) ≤
        ((1 - (Mf : ℝ) * r) ^ (2 : ℕ))⁻¹ * inner ℝ v (hessian f x v)) := by
  let r := ‖y - x‖[f; x]
  let d := y - x
  let z : ℝ → E := fun t ↦ x + t • d
  have hr_lt : r < 1 / (Mf : ℝ) := by
    simpa [r] using (mem_openDikinEllipsoid_iff f x y _).mp hy
  have hfactor_pos : 0 < 1 - (Mf : ℝ) * r := by
    simpa [r] using exact_local_radius_factor_pos (f := f) (Mf := Mf) hy
  have hxPos : (hessian f x).IsPositive := hpsd (left_mem_segment ℝ x y)
  have hyPos : (hessian f y).IsPositive := hpsd (right_mem_segment ℝ x y)
  have hz_segment : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → z t ∈ segment ℝ x y := by
    intro t ht
    simpa [z, d, AffineMap.lineMap_apply_module', add_comm] using lineMap_mem_segment ℝ x y ht
  have hz_dom : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → z t ∈ dom := by
    intro t ht
    exact hsegment (hz_segment ht)
  have hdiag_slice :
      ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
        |thirdDirectionalDerivative f (z t) d| /
            (2 * ‖d‖[f; z t] ^ (3 : ℕ)) ≤ (Mf : ℝ) := by
    intro t ht
    simpa [z, d] using
      segment_diagonal_slice_quotient_le
        (f := f) (Mf := Mf) (x := x) (y := y) hthird ht
  have hcont_segment : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ContDiffAt ℝ 3 f (z t) := by
    intro t ht
    exact hcont.contDiffAt (hdom_open.mem_nhds (hz_dom ht))
  have hpsd_segment : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → (hessian f (z t)).IsPositive := by
    intro t ht
    exact hpsd (hz_segment ht)
  have hthird_segment :
      ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ u : E,
        |thirdDirectionalDerivative f (z t) u| ≤
          2 * (Mf : ℝ) * ‖u‖[f; z t] ^ (3 : ℕ) := by
    intro t ht u
    exact hthird (hz_segment ht) u
  have hpsi_deriv_bounds :
      ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ v : E,
        let ψ : ℝ → ℝ := fun s ↦ inner ℝ v (hessian f (z s) v);
        -2 * (Mf : ℝ) * ‖d‖[f; z t] * ψ t ≤ deriv ψ t ∧
          deriv ψ t ≤ 2 * (Mf : ℝ) * ‖d‖[f; z t] * ψ t := by
    intro t ht v
    simpa [d] using
      segment_scalarized_hessian_deriv_bounds
        (Mf := Mf) (f := f) (x := x) (y := y) (z := z) rfl
        hcont_segment hpsd_segment hthird_segment ht v
  have hweighted :
      ∀ v : E,
        let ψ : ℝ → ℝ := fun s ↦ inner ℝ v (hessian f (z s) v);
        MonotoneOn
            (fun t ↦ ψ t / (1 - t * ((Mf : ℝ) * r)) ^ (2 : ℕ))
            (Set.Icc (0 : ℝ) 1) ∧
          AntitoneOn
            (fun t ↦ (1 - t * ((Mf : ℝ) * r)) ^ (2 : ℕ) * ψ t)
            (Set.Icc (0 : ℝ) 1) := by
    intro v
    have hη_cont : ContinuousOn (fun t ↦ ‖d‖[f; z t]) (Set.Icc (0 : ℝ) 1) := by
      -- The continuation step can now use continuity of the displacement local norm explicitly.
      simpa [d] using
        segmentDisplacementLocalNorm_continuousOn
          (f := f) (x := x) (y := y) (z := z) rfl hcont_segment
    have hrecip_between :
        ∀ {s t : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → s ≤ t →
          (∀ u ∈ Set.Icc s t, 0 < ‖d‖[f; z u]) →
            (‖d‖[f; z s])⁻¹ - (Mf : ℝ) * (t - s) ≤
              (‖d‖[f; z t])⁻¹ := by
      intro s t hs ht hst hpos
      -- The new two-point bridge removes the rigid dependence on prefixes from `t = 0`.
      simpa [d, z] using
        segmentReciprocalLocalNorm_lowerBound_between
          (dom := dom) (Mf := Mf) (f := f) (x := x) (y := y)
          hdom_open hcont hsegment hpsd hthird hs ht hst hpos
    have hη_bound :
        ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
          ‖d‖[f; z t] ≤ r / (1 - t * ((Mf : ℝ) * r)) := by
      -- the local continuity and the two-point reciprocal bridge suffice to
      -- globalize the source transport factor on the whole segment.
      intro t ht
      simpa [d, z, r] using
        segmentDisplacementLocalNorm_transportBound
          (Mf := Mf) (f := f) (x := x) (y := y) (z := z) rfl
          hr_lt hη_cont hrecip_between ht
    simpa [d, z, r] using
      weightedScalarizedHessianMonotonicity_of_transport
        (Mf := Mf) (f := f) (x := x) (y := y) (z := z) rfl
        hr_lt hcont_segment hpsd_segment hpsi_deriv_bounds hη_bound v
  simpa [r, d, z] using
    weighted_scalarized_hessian_endpoint_bounds
      (Mf := Mf) (f := f) (x := x) (y := y) (z := z) rfl hfactor_pos
      hweighted

/-- If `f` is `C³` on an open set containing the segment from `x` to `y`, its
third directional derivative satisfies the local-norm bound with constant `M_f` along
that segment, the Hessian is positive along the segment, and `y ∈ W⁰[f; x](1 / M_f)`, then with
`r = ‖y - x‖[f; x]` the Hessians at `x` and `y` satisfy the Loewner-order bounds
`(1 - M_f r)^2 • ∇²f(x) ≤ ∇²f(y) ≤ (1 - M_f r)⁻² • ∇²f(x)`. -/
theorem _root_.hessian_loewner_bounds_along_segment
    {dom : Set E} {Mf : NNReal} {f : E → ℝ} {x y : E}
    (hdom_open : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    (hsegment : segment ℝ x y ⊆ dom)
    (hpsd : ∀ ⦃z : E⦄, z ∈ segment ℝ x y → (hessian f z).IsPositive)
    (hthird : ∀ ⦃z : E⦄ (_hz : z ∈ segment ℝ x y) (u : E),
      |thirdDirectionalDerivative f z u| ≤
        2 * (Mf : ℝ) * ‖u‖[f; z] ^ (3 : ℕ))
    (hy : y ∈ W⁰[f; x](1 / (Mf : ℝ))) :
    let r := ‖y - x‖[f; x]
    ((1 - (Mf : ℝ) * r) ^ (2 : ℕ)) • hessian f x ≤ hessian f y ∧
      hessian f y ≤ ((1 - (Mf : ℝ) * r) ^ (2 : ℕ))⁻¹ • hessian f x := by
  let r := ‖y - x‖[f; x]
  have hxPos : (hessian f x).IsPositive := hpsd (left_mem_segment ℝ x y)
  have hyPos : (hessian f y).IsPositive := hpsd (right_mem_segment ℝ x y)
  -- Reduce the operator comparison to the scalarized quadratic-form bounds at the exact radius.
  have hscalar :
      (∀ v : E,
        ((1 - (Mf : ℝ) * r) ^ (2 : ℕ)) * inner ℝ v (hessian f x v) ≤
          inner ℝ v (hessian f y v)) ∧
      (∀ v : E,
        inner ℝ v (hessian f y v) ≤
          ((1 - (Mf : ℝ) * r) ^ (2 : ℕ))⁻¹ * inner ℝ v (hessian f x v)) := by
    simpa [r] using
      scalarized_hessian_quadratic_bounds_along_segment
        hdom_open hcont hsegment hpsd hthird hy
  rcases hscalar with ⟨hlower, hupper⟩
  -- Reassemble the scalarized bounds into the two Loewner-order inequalities.
  simpa [r] using
    loewner_bounds_of_scalarized_hessian_bounds
      (f := f)
      (x := x)
      (y := y)
      (coeff := ((1 - (Mf : ℝ) * r) ^ (2 : ℕ)))
      hxPos hyPos hlower hupper

omit [CompleteSpace E] in
/-- Multiplying a positive continuous linear operator by a larger real scalar increases it
in the Loewner order. -/
private lemma positive_operator_smul_mono
    {A : E →L[ℝ] E} (hA : 0 ≤ A) {a b : ℝ} (hab : a ≤ b) :
    a • A ≤ b • A := by
  -- Rewrite the comparison as positivity of the difference scalar multiple `(b - a) • A`.
  have hba : 0 ≤ b - a := by
    linarith
  have hAPos : A.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  rw [ContinuousLinearMap.le_def]
  simpa [sub_smul] using hAPos.smul_of_nonneg hba

namespace IsSelfConcordantOnWith

/-- For a self-concordant function and two points in its domain with
`‖y - x‖[f; x] < r < 1 / M_f`, the squared factor at the exact Hessian local displacement
and its reciprocal give lower and upper Loewner bounds for the Hessian at `y`
in terms of the Hessian at `x`. -/
lemma hessian_loewner_bounds_of_exact_local_radius
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hself : IsSelfConcordantOnWith dom Mf f)
    {x y : E} {r : ℝ} (hx : x ∈ dom) (hy : y ∈ dom) (hr : r < 1 / (Mf : ℝ))
    (hxy : y ∈ W⁰[f; x](r)) :
    ((1 - (Mf : ℝ) * ‖y - x‖[f; x]) ^ (2 : ℕ)) • hessian f x ≤ hessian f y ∧
      hessian f y ≤ ((1 - (Mf : ℝ) * ‖y - x‖[f; x]) ^ (2 : ℕ))⁻¹ • hessian f x := by
  have hsegment : segment ℝ x y ⊆ dom := hself.convex_domain.segment_subset hx hy
  have hxy_inv : y ∈ W⁰[f; x](1 / (Mf : ℝ)) :=
    (mem_openDikinEllipsoid_iff f x y _).2
      (((mem_openDikinEllipsoid_iff f x y r).1 hxy).trans hr)
  refine _root_.hessian_loewner_bounds_along_segment
    hself.isOpen_domain hself.contDiffOn hsegment
    ?_ ?_ hxy_inv
  · intro z hz
    exact hself.hessian_isPositive (hsegment hz)
  · intro z hz u
    rw [thirdDirectionalDerivative_eq_iteratedFDeriv_of_mem
      hself.isOpen_domain hself.contDiffOn (hsegment hz)]
    exact hself.third_deriv_bound (hsegment hz) u

/-- If `f` is self-concordant on `dom`, both endpoints belong to `dom`, and the Hessian local
displacement is strictly less than `r < 1 / M_f`, then the Hessian at `y` is bounded in the
Loewner order by the Hessian at `x` scaled by `(1 - M_f r)^2` and its reciprocal. -/
theorem hessian_loewner_bounds_of_mem_openDikinEllipsoid
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hself : IsSelfConcordantOnWith dom Mf f)
    {x y : E} {r : ℝ} (hx : x ∈ dom) (hy : y ∈ dom) (hr : r < 1 / (Mf : ℝ))
    (hxy : y ∈ W⁰[f; x](r)) :
    ((1 - (Mf : ℝ) * r) ^ (2 : ℕ)) • hessian f x ≤ hessian f y ∧
      hessian f y ≤ ((1 - (Mf : ℝ) * r) ^ (2 : ℕ))⁻¹ • hessian f x := by
  -- First compare at the exact local radius `‖y - x‖[f; x]`, then weaken to the user radius `r`.
  rcases hessian_loewner_bounds_of_exact_local_radius hself hx hy hr hxy with
    ⟨hexact_lower, hexact_upper⟩
  have hHx_nonneg : 0 ≤ hessian f x := by
    exact
      ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (hself.hessian_isPositive hx)
  have hρ_lt_r : ‖y - x‖[f; x] < r := by
    simpa using (mem_openDikinEllipsoid_iff f x y r).1 hxy
  have hρ_nonneg : 0 ≤ ‖y - x‖[f; x] := hessianLocalNorm_nonneg f x (y - x)
  have hMf_nonneg : 0 ≤ (Mf : ℝ) := Mf.2
  have hMf_pos : 0 < (Mf : ℝ) := by
    -- The Dikin step forces `Mf > 0`; otherwise `r < 1 / Mf` would contradict `ρ < r`.
    by_contra hMf_not_pos
    have hMf_eq_zero : (Mf : ℝ) = 0 :=
      le_antisymm (le_of_not_gt hMf_not_pos) hMf_nonneg
    have hr_neg : r < 0 := by
      simpa [hMf_eq_zero] using hr
    exact not_lt_of_ge (le_trans hρ_nonneg (le_of_lt hρ_lt_r)) hr_neg
  have hr_factor_pos : 0 < 1 - (Mf : ℝ) * r := by
    have hmul_lt_one : (Mf : ℝ) * r < 1 := by
      simpa [mul_comm] using (lt_div_iff₀ hMf_pos).1 hr
    linarith
  have hρ_factor_pos : 0 < 1 - (Mf : ℝ) * ‖y - x‖[f; x] :=
    exact_local_radius_factor_pos
      ((mem_openDikinEllipsoid_iff f x y _).2 (hρ_lt_r.trans hr))
  have hcoeff_le :
      ((1 - (Mf : ℝ) * r) ^ (2 : ℕ)) ≤
        ((1 - (Mf : ℝ) * ‖y - x‖[f; x]) ^ (2 : ℕ)) := by
    have hbase_le :
        1 - (Mf : ℝ) * r ≤ 1 - (Mf : ℝ) * ‖y - x‖[f; x] := by
      nlinarith
    exact pow_le_pow_left₀ (le_of_lt hr_factor_pos) hbase_le 2
  have hcoeff_inv_le :
      ((1 - (Mf : ℝ) * ‖y - x‖[f; x]) ^ (2 : ℕ))⁻¹ ≤
        ((1 - (Mf : ℝ) * r) ^ (2 : ℕ))⁻¹ := by
    have hcoeff_pos : 0 < ((1 - (Mf : ℝ) * r) ^ (2 : ℕ)) := by positivity
    have hρ_coeff_pos : 0 < ((1 - (Mf : ℝ) * ‖y - x‖[f; x]) ^ (2 : ℕ)) := by
      positivity
    exact (inv_le_inv₀ hρ_coeff_pos hcoeff_pos).2 hcoeff_le
  constructor
  · -- Enlarge the scalar factor on the positive operator `hessian f x`.
    exact le_trans (positive_operator_smul_mono hHx_nonneg hcoeff_le) hexact_lower
  · -- The inverse factors reverse in the same monotone way.
    exact le_trans hexact_upper (positive_operator_smul_mono hHx_nonneg hcoeff_inv_le)

end IsSelfConcordantOnWith

/-- A positive lower bound `σ₂` for the Hessian quadratic form in direction `v`
bounds the ambient norm of `v` by its Hessian local norm divided by `√σ₂`. -/
private lemma norm_le_hessianLocalNorm_div_sqrt {f : E → ℝ} {σ2 : ℝ} {x v : E}
    (hσ2 : 0 < σ2) (hquad : σ2 * ‖v‖ ^ (2 : ℕ) ≤ inner ℝ v (hessian f x v)) :
    ‖v‖ ≤ ‖v‖[f; x] / Real.sqrt σ2 := by
  -- Take square roots in the Hessian quadratic-form lower bound and divide by `√σ₂`.
  have hsqrt :
      Real.sqrt σ2 * ‖v‖ ≤ ‖v‖[f; x] := by
    calc
      Real.sqrt σ2 * ‖v‖ = Real.sqrt (σ2 * ‖v‖ ^ (2 : ℕ)) := by
        rw [Real.sqrt_mul (show 0 ≤ σ2 by linarith)]
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg v)]
      _ ≤ Real.sqrt (inner ℝ v (hessian f x v)) := Real.sqrt_le_sqrt hquad
      _ = ‖v‖[f; x] := by rw [hessianLocalNorm_def]
  exact (le_div_iff₀ (Real.sqrt_pos.2 hσ2)).2 (by simpa [mul_comm] using hsqrt)

/-- Strong convexity with positive modulus `σ₂` and an `L₃`-Lipschitz Hessian
bound the directional Hessian quadratic form by the Hessian quadratic form
scaled by `L₃ / (σ₂ √σ₂)` times the Hessian local norm of the direction. -/
private lemma directional_hessian_quadratic_form_le
    {σ2 : ℝ} {L3 : NNReal} (hf_strong : StrongConvexOn Set.univ σ2 f)
    (hσ2 : 0 < σ2) (hf_hessian : f ∈ Set.ofPred (HasLipschitzContinuousHessian L3))
    {x u v : E} :
    inner ℝ ((fderiv ℝ (hessian f) x u) v) v ≤
      (((L3 : ℝ) / (σ2 * Real.sqrt σ2)) * ‖u‖[f; x]) * inner ℝ v (hessian f x v) := by
  have hderiv_norm :
      ‖fderiv ℝ (hessian f) x‖ ≤ (L3 : ℝ) := by
    simpa using
      (norm_fderiv_le_of_lipschitz ℝ
        (HasLipschitzContinuousHessian.lipschitz hf_hessian) (x₀ := x))
  have hf_C2 := (show HasLipschitzContinuousHessian L3 f from hf_hessian).contDiff
  have hquad (w : E) : σ2 * ‖w‖ ^ (2 : ℕ) ≤ inner ℝ w (hessian f x w) := by
    rw [real_inner_comm (hessian f x w) w]
    exact (strongConvexOn_iff_hessian_quadratic_form_lower_bound
      (Q := Set.univ) hσ2 convex_univ (by simp) hf_C2.continuous.continuousOn
      hf_C2.contDiffOn).mp hf_strong x (by simp) w
  have hu_norm : ‖u‖ ≤ ‖u‖[f; x] / Real.sqrt σ2 :=
    norm_le_hessianLocalNorm_div_sqrt hσ2 (hquad u)
  have hv_quad := hquad v
  have hA_norm :
      ‖fderiv ℝ (hessian f) x u‖ ≤ (L3 : ℝ) * ‖u‖ := by
    calc
      ‖fderiv ℝ (hessian f) x u‖ ≤ ‖fderiv ℝ (hessian f) x‖ * ‖u‖ := by
        exact ContinuousLinearMap.le_opNorm (fderiv ℝ (hessian f) x) u
      _ ≤ (L3 : ℝ) * ‖u‖ := by
        gcongr
  have hv_nonneg : 0 ≤ inner ℝ v (hessian f x v) := by
    have hσ_norm_nonneg : 0 ≤ σ2 * ‖v‖ ^ (2 : ℕ) := by positivity
    exact le_trans hσ_norm_nonneg hv_quad
  have hnorm_sq_le :
      ((L3 : ℝ) * ‖u‖) * ‖v‖ ^ (2 : ℕ) ≤
        (((L3 : ℝ) / σ2) * ‖u‖) * inner ℝ v (hessian f x v) := by
    have hbase : ‖v‖ ^ (2 : ℕ) ≤ inner ℝ v (hessian f x v) / σ2 := by
      exact (le_div_iff₀ hσ2).2 <| by simpa [mul_comm] using hv_quad
    have hA_nonneg : 0 ≤ (L3 : ℝ) * ‖u‖ := by positivity
    exact
      (mul_le_mul_of_nonneg_left hbase hA_nonneg).trans_eq <| by
        ring_nf
  have hcoeff_le :
      (((L3 : ℝ) / σ2) * ‖u‖) * inner ℝ v (hessian f x v) ≤
        (((L3 : ℝ) / (σ2 * Real.sqrt σ2)) * ‖u‖[f; x]) * inner ℝ v (hessian f x v) := by
    have hmain :
        ((L3 : ℝ) / σ2) * ‖u‖ ≤
          ((L3 : ℝ) / (σ2 * Real.sqrt σ2)) * ‖u‖[f; x] := by
      have hstep :
          ((L3 : ℝ) / σ2) * ‖u‖ ≤
            ((L3 : ℝ) / σ2) * (‖u‖[f; x] / Real.sqrt σ2) := by
        exact mul_le_mul_of_nonneg_left hu_norm (by positivity)
      calc
        ((L3 : ℝ) / σ2) * ‖u‖
            ≤ ((L3 : ℝ) / σ2) * (‖u‖[f; x] / Real.sqrt σ2) := hstep
        _ = ((L3 : ℝ) / (σ2 * Real.sqrt σ2)) * ‖u‖[f; x] := by
          field_simp [hσ2.ne', Real.sqrt_ne_zero'.2 hσ2]
    exact mul_le_mul_of_nonneg_right hmain hv_nonneg
  -- Start from the operator-norm control on `D(∇²f)(x)` and rewrite the ambient norms using the
  -- strong-convexity lower bound on `∇²f(x)`.
  calc
    inner ℝ ((fderiv ℝ (hessian f) x u) v) v
        ≤ |inner ℝ ((fderiv ℝ (hessian f) x u) v) v| := le_abs_self _
    _ ≤ ‖(fderiv ℝ (hessian f) x u) v‖ * ‖v‖ := by
          simpa [real_inner_comm] using abs_real_inner_le_norm ((fderiv ℝ (hessian f) x u) v) v
    _ ≤ (‖fderiv ℝ (hessian f) x u‖ * ‖v‖) * ‖v‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm (fderiv ℝ (hessian f) x u) v
    _ = ‖fderiv ℝ (hessian f) x u‖ * ‖v‖ ^ (2 : ℕ) := by ring
    _ ≤ ((L3 : ℝ) * ‖u‖) * ‖v‖ ^ (2 : ℕ) := by
          gcongr
    _ ≤ (((L3 : ℝ) / σ2) * ‖u‖) * inner ℝ v (hessian f x v) := hnorm_sq_le
    _ ≤ (((L3 : ℝ) / (σ2 * Real.sqrt σ2)) * ‖u‖[f; x]) * inner ℝ v (hessian f x v) := hcoeff_le

end ConvexAnalysis

namespace StrongConvexOn

open scoped ConvexAnalysis.HessianLocalNorm

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {σ2 : ℝ} {L3 : NNReal}

/-- For a globally `σ₂`-strongly convex function with `σ₂ > 0` and an
`L₃`-Lipschitz Hessian, at each `C³` point `x` the directional derivative of the Hessian
is bounded above in Loewner order by the Hessian at `x` scaled by
`L₃ / (σ₂ √σ₂)` times the Hessian local norm of the direction. -/
theorem fderiv_hessian_le_of_mem_C22
    (hf_strong : StrongConvexOn Set.univ σ2 f) (hσ2 : 0 < σ2)
    (hf_hessian : f ∈ Set.ofPred (HasLipschitzContinuousHessian L3))
    {x u : E} (h_contDiffAt : ContDiffAt ℝ 3 f x) :
    fderiv ℝ (hessian f) x u ≤
      (((L3 : ℝ) / (σ2 * Real.sqrt σ2)) * ‖u‖[f; x]) • hessian f x := by
  -- The operator gap is positive by symmetry and the scalar quadratic-form bound.
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
  constructor
  · have hH_symm : (hessian f x).IsSymmetric :=
      (hessian_isSelfAdjoint
        (h_contDiffAt.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))).isSymmetric
    have hA_symm : (fderiv ℝ (hessian f) x u).IsSymmetric :=
      ConvexAnalysis.third_derivative_operator_isSymmetric h_contDiffAt
    exact (LinearMap.IsSymmetric.smul
      (c := (((L3 : ℝ) / (σ2 * Real.sqrt σ2)) * ‖u‖[f; x]))
      (by simp) hH_symm).sub hA_symm
  · intro v
    have hquad : inner ℝ ((fderiv ℝ (hessian f) x u) v) v ≤
        (((L3 : ℝ) / (σ2 * Real.sqrt σ2)) * ‖u‖[f; x]) * inner ℝ v (hessian f x v) :=
      ConvexAnalysis.directional_hessian_quadratic_form_le hf_strong hσ2 hf_hessian
    rw [real_inner_comm (hessian f x v) v] at hquad
    simpa [inner_sub_left, real_inner_smul_left] using sub_nonneg.mpr hquad

/-- A globally `C³` function that is `σ₂`-strongly convex with `σ₂ > 0` and has an
`L₃`-Lipschitz Hessian is self-concordant on the whole space with modulus
`L₃ / (2 σ₂ √σ₂)`. -/
theorem isSelfConcordantOnWith_of_mem_C22
    (hf_strong : StrongConvexOn Set.univ σ2 f) (hσ2 : 0 < σ2)
    (hf_hessian : f ∈ Set.ofPred (HasLipschitzContinuousHessian L3))
    (h_contDiff : ContDiff ℝ 3 f) :
    ConvexAnalysis.IsSelfConcordantOnWith Set.univ
      (strongConvexSelfConcordanceConstant σ2 L3) f := by
  refine ConvexAnalysis.IsSelfConcordantOnWith.of_fderiv_hessian_le
    isOpen_univ h_contDiff.contDiffOn ?_ ?_
  · simpa [strongConvexOn_zero] using (hf_strong.mono hσ2.le : StrongConvexOn Set.univ 0 f)
  · intro x _hx u
    rw [two_mul_coe_strongConvexSelfConcordanceConstant hσ2]
    exact hf_strong.fderiv_hessian_le_of_mem_C22 hσ2 hf_hessian h_contDiff.contDiffAt

end StrongConvexOn
