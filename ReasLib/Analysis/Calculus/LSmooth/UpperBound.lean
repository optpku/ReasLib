/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2023 Chenyi Li, Ziyu Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Yuxuan Wu, Junda Ying,
         Hongjia Chen, Shengyang Xu, Zaiwen Wen
-/
module
public import ReasLib.Analysis.Calculus.LSmooth
public import ReasLib.Analysis.Normed.Dual
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import ReasLib.Analysis.Calculus.Gradient.Optimality
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Quadratic upper bounds for smooth functions on convex domains -/
public section
open Set

/-- Lipschitz control of the derivative gives a quadratic upper model along each segment.
The objective need not be convex; the constant may be zero. -/
theorem is_l_smooth_on.upper_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} {L : NNReal}
    (hf : is_l_smooth_on f s L) (hs : Convex ℝ s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    f y ≤ f x + fderiv ℝ f x (y - x) + (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  let l : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  let g := f ∘ l
  let g' := fun t ↦ fderiv ℝ f (l t) (y - x)
  let K : ℝ := L * ‖y - x‖ ^ 2
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (g' t) t :=
    ((hf.1 _ (hs.lineMap_mem hx hy ht)).hasFDerivAt).comp_hasDerivAt t
      AffineMap.hasDerivAt_lineMap
  have hg' (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : g' t ≤ g' 0 + K * t := by
    have hbound := (lipschitzOnWith_iff_norm_sub_le.mp hf.2)
      (hs.lineMap_mem hx hy ⟨ht.1, ht.2.le⟩) hx
    have hnorm : ‖g' t - g' 0‖ ≤ K * t := by
      calc
        _ = ‖(fderiv ℝ f (l t) - fderiv ℝ f x) (y - x)‖ := by simp [g', l]
        _ ≤ ‖fderiv ℝ f (l t) - fderiv ℝ f x‖ * ‖y - x‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((L : ℝ) * ‖l t - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
        _ = K * t := by
          simp only [l, AffineMap.lineMap_apply_module', add_sub_cancel_right,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, K]
          ring
    have hle := (le_abs_self (g' t - g' 0)).trans hnorm
    linarith
  let B := fun t : ℝ ↦ g 0 + t * g' 0 + t ^ 2 * (K / 2)
  have hB (t : ℝ) : HasDerivAt B (g' 0 + K * t) t := by
    convert! (((hasDerivAt_id t).mul_const (g' 0)).const_add (g 0)).add
      (((hasDerivAt_id t).pow 2).mul_const (K / 2)) using 1
    simp only [id_eq]
    ring
  have he : g 1 ≤ B 1 := image_le_of_deriv_right_le_deriv_boundary
    (HasDerivAt.continuousOn hd)
    (fun t ht ↦ (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (by simp [B]) (HasDerivAt.continuousOn (fun t _ ↦ hB t))
    (fun t _ ↦ (hB t).hasDerivWithinAt) hg' (by norm_num)
  simpa [g, B, g', K, l, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using he

section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a convex subset `D` of a real normed space, `L`-smoothness gives a quadratic
upper model between any two points of `D`, with the Fréchet derivative as its linear term. -/
theorem is_l_smooth_on_fderiv_descent {L : NNReal} {D : Set E} {f : E → ℝ}
    (hD : Convex ℝ D) (hf : is_l_smooth_on f D L)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    f y ≤
      f x + fderiv ℝ f x (y - x) + ((L : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ) :=
  hf.upper_bound hD hx hy

/-- On the whole space, `L`-smoothness gives an unrestricted quadratic upper model
with the Fréchet derivative as its linear term. -/
theorem is_l_smooth_on_univ_fderiv_descent {L : NNReal} {f : E → ℝ}
    (hf : is_l_smooth_on f Set.univ L) (x y : E) :
    f y ≤
      f x + fderiv ℝ f x (y - x) + ((L : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ) :=
  hf.upper_bound convex_univ (by simp) (by simp)

end

section

universe u

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `D` is convex and `f` is `L`-smooth on `D` in a real Hilbert space, then
`f y ≤ f x + ⟪∇ f x, y - x⟫ + (L / 2) * ‖x - y‖²` for all `x, y ∈ D`.
The gradient is the ambient gradient, using differentiability at each point of `D`. -/
theorem is_l_smooth_on_descent_lemma {L : NNReal} {D : Set E} {f : E → ℝ}
    (hD : Convex ℝ D) (hf : is_l_smooth_on f D L)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    f y ≤
      f x + inner ℝ (∇ f x) (y - x) + ((L : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) := by
  have hx_diff : DifferentiableAt ℝ f x := hf.1 x hx
  have h := hf.upper_bound hD hx hy
  rw [HasGradientAt.fderiv_apply hx_diff.hasGradientAt, norm_sub_rev] at h
  exact h

/-- On the whole real Hilbert space, `L`-smoothness gives a quadratic upper model
with the ambient gradient field as its linear term. -/
theorem is_l_smooth_on_univ_descent_lemma {L : NNReal} {f : E → ℝ}
    (hf : is_l_smooth_on f Set.univ L) (x y : E) :
    f y ≤
      f x + inner ℝ (∇ f x) (y - x) + ((L : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) := by
  simpa using is_l_smooth_on_descent_lemma convex_univ hf (by simp) (by simp)

namespace ReasLib.Analysis.Calculus

variable {L : NNReal} {f : E → ℝ}

/-- Everywhere gradient witnesses and a Lipschitz gradient imply continuous differentiability. -/
theorem contDiff_one_of_hasGradientAt_lipschitz
    (hgrad : ∀ x : E, HasGradientAt f (∇ f x) x)
    (hgrad_lipschitz : LipschitzWith L (∇ f)) :
    ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hgrad x).differentiableAt, ?_⟩
  have hEq : fderiv ℝ f = fun x ↦ InnerProductSpace.toDual ℝ E (∇ f x) := by
    funext x
    exact (hgrad x).hasFDerivAt.fderiv
  rw [hEq]
  exact (InnerProductSpace.toDual ℝ E).continuous.comp hgrad_lipschitz.continuous

/-- At a global minimizer of an objective with an everywhere witnessed Lipschitz gradient,
the quadratic upper model bounds the objective gap by half the Lipschitz constant times
the squared distance to the minimizer. -/
theorem gap_le_half_mul_sqdist_of_isMinOn
    (hgrad : ∀ x : E, HasGradientAt f (∇ f x) x)
    (hgrad_lipschitz : LipschitzWith L (∇ f))
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar) (x0 : E) :
    f x0 - f xStar ≤ ((L : ℝ) / 2) * ‖x0 - xStar‖ ^ (2 : ℕ) := by
  have hsmooth : is_l_smooth_on f Set.univ L :=
    is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr
      ⟨fun x _ ↦ (hgrad x).differentiableAt, hgrad_lipschitz.lipschitzOnWith⟩
  have h := is_l_smooth_on_univ_descent_lemma hsmooth xStar x0
  simpa [sub_le_iff_le_add, hxStar.gradient_eq_zero, norm_sub_rev xStar x0, add_comm] using h

end ReasLib.Analysis.Calculus

end

namespace ReasLib.Analysis.Calculus

/-- For a differentiable function, the derivative along `t ↦ t • w + v` pairs the gradient
with the direction `w`. -/
private lemma hasDerivAt_along_ray {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} (hh : Differentiable ℝ h) (w v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ h (s • w + v)) (inner ℝ w (gradient h (t • w + v))) t := by
  -- The path has constant velocity, so the chain rule evaluates the derivative on `w`.
  have pathDeriv : HasDerivAt (fun s : ℝ ↦ s • w + v) w t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).add_const v
  simpa only [Function.comp_def, ← inner_gradient_left, real_inner_comm] using!
    (hh (t • w + v)).hasFDerivAt.comp_hasDerivAt t pathDeriv

/-- Along a ray, a Lipschitz gradient increases its pairing with
the direction by at most `((L : ℝ) * ‖w‖ ^ 2) * t` for `0 ≤ t`. -/
private lemma inner_gradient_increment_along_ray_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {L : NNReal}
    (hLip : LipschitzWith L (gradient h)) (w v : E) {t : ℝ} (ht : 0 ≤ t) :
    inner ℝ w (gradient h (t • w + v)) - inner ℝ w (gradient h v) ≤
      ((L : ℝ) * ‖w‖ ^ 2) * t := by
  -- Lipschitz continuity bounds the gradient increment by the distance along the ray.
  have increment : ‖gradient h (t • w + v) - gradient h v‖ ≤ (L : ℝ) * (t * ‖w‖) := by
    simpa only [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      using hLip.dist_le_mul (t • w + v) v
  -- Cauchy–Schwarz bounds the directional increment by one more factor of `‖w‖`.
  rw [← inner_sub_right]
  calc
    _ ≤ ‖w‖ * ‖gradient h (t • w + v) - gradient h v‖ := real_inner_le_norm _ _
    _ ≤ ‖w‖ * ((L : ℝ) * (t * ‖w‖)) := mul_le_mul_of_nonneg_left increment (norm_nonneg w)
    _ = ((L : ℝ) * ‖w‖ ^ 2) * t := by ring

/-- An affine upper bound `a + b * t` on the derivative over
`Set.Icc 0 1` gives the endpoint bound `g 1 ≤ g 0 + a + b / 2`. -/
private lemma endpoint_le_of_affine_derivative_bound {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, g' t ≤ a + b * t) :
    g 1 ≤ g 0 + a + b / 2 := by
  -- Subtract the quadratic model so the derivative of the residual is nonpositive.
  let residual : ℝ → ℝ := fun t ↦ g t - (t * a + (b / 2) * (t * t))
  have residualDeriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt residual (g' t - (a + b * t)) t := by
    have idDeriv := hasDerivAt_id' t
    have modelSlope : 1 * a + (b / 2) * (1 * t + t * 1) = a + b * t := by ring
    simpa only [modelSlope, residual, Pi.sub_def, Pi.add_def, Pi.mul_def] using!
      (hg t ht).sub ((idDeriv.mul_const a).add ((idDeriv.mul idDeriv).const_mul (b / 2)))
  -- Antitonicity compares the residual at the two endpoints.
  have residualAntitone : AntitoneOn residual (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (residualDeriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (residualDeriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ sub_nonpos.mpr (hbound t (interior_subset ht)))
  have endpoints := residualAntitone (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [residual, one_mul, mul_one, zero_mul, mul_zero, add_zero, sub_zero] at endpoints
  linarith only [endpoints]

/-- On a complete real inner product space, a differentiable function with an
`Lh`-Lipschitz gradient is bounded above by its linearization at `v` plus
`((Lh : ℝ) / 2) * ‖u - v‖ ^ 2`. -/
private lemma differentiable_le_quadratic_model {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {Lh : NNReal}
    (hh : Differentiable ℝ h) (hLip : LipschitzWith Lh (gradient h)) (u v : E) :
    h u ≤ h v + inner ℝ (u - v) (gradient h v) + ((Lh : ℝ) / 2) * ‖u - v‖ ^ 2 := by
  -- Restrict to the segment from `v` to `u` and bound its derivative by an affine function.
  let w := u - v
  have slopeBound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      inner ℝ w (gradient h (t • w + v)) ≤
        inner ℝ w (gradient h v) + ((Lh : ℝ) * ‖w‖ ^ 2) * t := by
    rw [add_comm (inner ℝ w (gradient h v))]
    exact sub_le_iff_le_add.mp (inner_gradient_increment_along_ray_le hLip w v ht.1)
  have segmentBound := endpoint_le_of_affine_derivative_bound
    (fun t _ ↦ hasDerivAt_along_ray hh w v t) slopeBound
  -- Evaluate the segment endpoints and put the Lipschitz coefficient in the stated form.
  have quadraticCoefficient : ((Lh : ℝ) * ‖w‖ ^ 2) / 2 = ((Lh : ℝ) / 2) * ‖w‖ ^ 2 := by
    ring
  simpa only [one_smul, zero_smul, zero_add, quadraticCoefficient, w, sub_add_cancel]
    using segmentBound

end ReasLib.Analysis.Calculus

/-- A `C¹` function on Euclidean space with an `Lh`-Lipschitz gradient at all points
lies below its first-order approximation at `v` plus the quadratic term
`((Lh : ℝ) / 2) * ‖u - v‖ ^ 2`. -/
theorem ContDiff.descentLemma {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {Lh : NNReal}
    (hSmooth : ContDiff ℝ 1 h) (hLip : LipschitzWith Lh (gradient h))
    (u v : EuclideanSpace ℝ (Fin d)) :
    h u ≤ h v + inner ℝ (u - v) (gradient h v) + ((Lh : ℝ) / 2) * ‖u - v‖ ^ 2 := by
  -- The Hilbert-space bound applies because `C¹` regularity gives differentiability.
  exact ReasLib.Analysis.Calculus.differentiable_le_quadratic_model hSmooth.differentiable_one hLip u v

/-- An ambient derivative that is Lipschitz on a convex set in the algebraic dual norm gives a
quadratic upper model with coefficient `L / 2` at each feasible base point in a finite-dimensional
real normed space. -/
theorem fderiv_upper_bound_of_dual_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E} (hQ_convex : Convex ℝ Q)
    {f : E → ℝ} (hf_diff : ∀ x ∈ Q, DifferentiableAt ℝ f x) {L : ℝ} (hL : 0 < L)
    (hgrad_lipschitz :
      forall x, x ∈ Q -> forall y, y ∈ Q ->
        Module.Dual.unitSphereSup ((fderiv ℝ f x).toLinearMap - (fderiv ℝ f y).toLinearMap) <=
          L * norm (x - y)) :
    forall x, x ∈ Q -> forall y, y ∈ Q ->
      f y <= f x + ((fderiv Real f x).toLinearMap) (y - x) +
        (L / 2) * norm (y - x) ^ 2 := by
  let K : NNReal := ⟨L, hL.le⟩
  have hsmooth : is_l_smooth_on f Q K := by
    refine is_l_smooth_on_iff.mpr ⟨hf_diff, ?_⟩
    intro x hx y hy
    have h := hgrad_lipschitz x hx y hy
    change Module.Dual.unitSphereSup
      (fderiv ℝ f x - fderiv ℝ f y).toLinearMap ≤ L * ‖x - y‖ at h
    rw [Module.Dual.unitSphereSup_eq_dualNorm, dualNorm_coeStrongDual_eq_norm] at h
    exact h
  intro x hx y hy
  exact hsmooth.upper_bound hQ_convex hx hy
