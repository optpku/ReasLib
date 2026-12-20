/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import ReasLib.Analysis.Calculus.ClarkeDifferential.ConvexComposite
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous
import ReasLib.Analysis.Convex.Lipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine-model decrease for convex composites

The model decrease `χ(x, d)` compares `h (f x)` with the value of the convex
outer function at the affine step `f x + Df(x) d`. Its maximum `ψ_t(x)` over
steps of norm at most `t` exists for nonnegative radii. At unit radius this
maximum vanishes exactly when the first-order directional model is everywhere
nonnegative. The module proves concavity of `χ` in the step and of `ψ_t` in the
radius, and continuity of `ψ_t` in the base point for a continuously
differentiable inner map.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 14.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

variable {n m : ℕ}

/-- The affine-model decrease χ(x, d) subtracts the value of h at the step
f x + A(x)ᵀ d from h (f x), where A(x) is the transposed Jacobian of f in the Euclidean bases. -/
@[expose] def compositeNonsmoothChi
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  h (f x) -
    h (f x + WithLp.toLp 2
      ((compositeNonsmoothJacobianTranspose f x).transpose.mulVec d.ofLp))

/-- The affine-model decrease is the difference of outer-function values at the base
and at the affine step computed by the Jacobian matrix. -/
@[simp] theorem compositeNonsmoothChi_apply
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)) :
    compositeNonsmoothChi h f x d =
      h (f x) -
        h (f x + WithLp.toLp 2
          ((compositeNonsmoothJacobianTranspose f x).transpose.mulVec d.ofLp)) :=
  rfl

/-- The set of affine-model decreases χ(x, d) attained by steps with norm at most t. -/
@[expose] def compositeNonsmoothPsiValueSet
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Set ℝ :=
  {r | ∃ d : EuclideanSpace ℝ (Fin n), ‖d‖ ≤ t ∧ compositeNonsmoothChi h f x d = r}

/-- A real number r belongs to the model decrease set at radius t exactly when a step
with norm at most t has decrease χ(x, d) equal to r. -/
@[simp] theorem mem_compositeNonsmoothPsiValueSet_iff
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (t r : ℝ) :
    r ∈ compositeNonsmoothPsiValueSet h f x t ↔
      ∃ d : EuclideanSpace ℝ (Fin n), ‖d‖ ≤ t ∧ compositeNonsmoothChi h f x d = r :=
  Iff.rfl

/-- The real supremum of the affine-model decreases χ(x, d) over steps with ‖d‖ ≤ t. -/
@[expose] def compositeNonsmoothPsi
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup (compositeNonsmoothPsiValueSet h f x t)

/-- The radius-dependent model decrease ψ_t(x) equals the real supremum of the set
of feasible decreases. -/
@[simp] theorem compositeNonsmoothPsi_eq_sSup
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    compositeNonsmoothPsi h f t x =
      sSup (compositeNonsmoothPsiValueSet h f x t) :=
  rfl

/-- If `r` is the greatest affine-model decrease at `x` over steps of norm at most `t`,
then the supremum model decrease `ψ_t(x)` equals `r`. -/
theorem compositeNonsmoothPsi_eq_of_isGreatest
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (hr : IsGreatest (compositeNonsmoothPsiValueSet h f x t) r) :
    compositeNonsmoothPsi h f t x = r := by
  rw [compositeNonsmoothPsi_eq_sSup]
  exact hr.csSup_eq

/-- If the affine-model decreases at `x` over steps of norm at most `t` have a greatest
element, then the supremum model decrease `ψ_t(x)` is itself that greatest element. -/
theorem compositeNonsmoothPsi_isGreatest
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (hr : IsGreatest (compositeNonsmoothPsiValueSet h f x t) r) :
    IsGreatest (compositeNonsmoothPsiValueSet h f x t) (compositeNonsmoothPsi h f t x) := by
  rw [compositeNonsmoothPsi_eq_of_isGreatest h f t x r hr]
  exact hr

/-- The affine-model decrease χ(x, d) is h (f x) minus h evaluated at the
Fréchet-derivative step f x + (fderiv ℝ f x) d. -/
theorem compositeNonsmoothChi_eq_sub_fderiv
    (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)) :
    compositeNonsmoothChi h f x d =
      h (f x) - h (f x + (fderiv ℝ f x) d) := by
  let A : Matrix (Fin m) (Fin n) ℝ :=
    LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (fderiv ℝ f x).toLinearMap
  have hA_toEuclidean :
      Matrix.toEuclideanLin A = (fderiv ℝ f x).toLinearMap := by
    -- Recover the Fréchet derivative from its Euclidean matrix representation.
    ext y i
    simp [A, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rw [compositeNonsmoothChi_apply]
  apply congrArg (fun z ↦ h (f x) - h z)
  calc
    f x +
        WithLp.toLp 2
          ((compositeNonsmoothJacobianTranspose f x).transpose.mulVec d.ofLp)
      = f x + Matrix.toEuclideanLin A d := by
          -- Replace the source matrix owner by the Euclidean linear map it represents.
          simp [A, compositeNonsmoothJacobianTranspose_eq, Matrix.toLpLin_apply]
    _ = f x + (fderiv ℝ f x) d := by
          -- Collapse the matrix action back to the canonical derivative.
          simp [hA_toEuclidean]

/-- For a globally convex outer function and fixed x, the model decrease χ(x, d)
is continuous in d. -/
private theorem continuous_compositeNonsmoothChi
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (h_convex : ConvexOn ℝ Set.univ h) :
    Continuous (fun d : EuclideanSpace ℝ (Fin n) ↦ compositeNonsmoothChi h f x d) := by
  have h_cont : Continuous h := by
    -- A convex function on the whole finite-dimensional space is continuous everywhere.
    rw [continuous_iff_continuousAt]
    intro y
    simpa [continuousWithinAt_univ] using (h_convex.continuousOn isOpen_univ y (by simp))
  have h_affine :
      Continuous (fun d : EuclideanSpace ℝ (Fin n) ↦ f x + (fderiv ℝ f x) d) := by
    -- The Fréchet derivative at the fixed base point is a continuous linear map in `d`.
    have h_linear : Continuous (fun d : EuclideanSpace ℝ (Fin n) ↦ (fderiv ℝ f x) d) :=
      ContinuousLinearMap.continuous (fderiv ℝ f x)
    exact continuous_const.add h_linear
  have h_model :
      Continuous (fun d : EuclideanSpace ℝ (Fin n) ↦ h (f x) - h (f x + (fderiv ℝ f x) d)) :=
    continuous_const.sub (h_cont.comp h_affine)
  -- Rewrite `χ` to its affine/derivative normal form and then use continuity of the model form.
  convert h_model using 1
  ext d
  rw [compositeNonsmoothChi_eq_sub_fderiv]

/-- For a globally convex outer function and t ≥ 0, χ(x, d) attains a maximum
on the closed ball of radius t about zero. -/
theorem exists_isMaxOn_compositeNonsmoothChi_closedBall
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t)
    (h_convex : ConvexOn ℝ Set.univ h) :
    ∃ dStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t,
      IsMaxOn (fun d : EuclideanSpace ℝ (Fin n) ↦ compositeNonsmoothChi h f x d)
        (Metric.closedBall 0 t) dStar := by
  have h_nonempty : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t).Nonempty := by
    refine ⟨0, ?_⟩
    simpa [Metric.mem_closedBall] using ht
  -- Compactness of the closed ball and continuity of `χ(x, ·)` give an exact maximizer.
  exact
    (isCompact_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := t)).exists_isMaxOn h_nonempty
      (continuous_compositeNonsmoothChi h f x h_convex).continuousOn

/-- The affine Fréchet-derivative step preserves convex combinations of directions. -/
private theorem compositeNonsmoothAffineStep_convexCombination
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x d₁ d₂ : EuclideanSpace ℝ (Fin n)) {a b : ℝ}
    (hab : a + b = 1) :
    f x + (fderiv ℝ f x) (a • d₁ + b • d₂) =
      a • (f x + (fderiv ℝ f x) d₁) + b • (f x + (fderiv ℝ f x) d₂) := by
  -- Expand the derivative across the convex combination and collect the constant base point.
  calc
    f x + (fderiv ℝ f x) (a • d₁ + b • d₂)
      = (1 : ℝ) • f x + (a • ((fderiv ℝ f x) d₁) + b • ((fderiv ℝ f x) d₂)) := by
          simp [map_add, map_smul]
    _ = (a + b) • f x + (a • ((fderiv ℝ f x) d₁) + b • ((fderiv ℝ f x) d₂)) := by
          rw [← hab]
    _ = a • (f x + (fderiv ℝ f x) d₁) + b • (f x + (fderiv ℝ f x) d₂) := by
          simp [smul_add, add_smul, add_assoc, add_left_comm]

/-- Along a scalar ray, χ(x, t • d) is h (f x) minus h evaluated at
f x + t • ((fderiv ℝ f x) d). -/
theorem compositeNonsmoothChi_ray_eq_sub_fderiv_smul
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    compositeNonsmoothChi h f x (t • d) =
      h (f x) - h (f x + t • ((fderiv ℝ f x) d)) := by
  rw [compositeNonsmoothChi_eq_sub_fderiv]
  simp [map_smul]

/-- For t ≥ 0, ψ_t(x) is the supremum of the image of the closed ball of radius t
about zero under d ↦ χ(x, d). -/
theorem compositeNonsmoothPsi_eq_sSup_image_closedBall
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (_ht : 0 ≤ t) :
    compositeNonsmoothPsi h f t x =
      sSup ((fun d : EuclideanSpace ℝ (Fin n) ↦ compositeNonsmoothChi h f x d) '' Metric.closedBall 0 t) := by
  have hset :
      compositeNonsmoothPsiValueSet h f x t =
        ((fun d : EuclideanSpace ℝ (Fin n) ↦ compositeNonsmoothChi h f x d) '' Metric.closedBall 0 t) := by
    ext r
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d, by simpa [Metric.mem_closedBall] using hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d, by simpa [Metric.mem_closedBall] using hd, rfl⟩
  -- Rewrite the source value-set definition to the closed-ball image interface.
  rw [compositeNonsmoothPsi_eq_sSup, hset]

/-- At a nonnegative radius t, any feasible maximizer of χ(x, ·) on the closed ball
of radius t about zero realizes the supremum ψ_t(x). -/
theorem compositeNonsmoothPsi_eq_compositeNonsmoothChi_of_isMaxOn_closedBall
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t)
    {dStar : EuclideanSpace ℝ (Fin n)}
    (hdStar : dStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t)
    (hmax : IsMaxOn (fun d : EuclideanSpace ℝ (Fin n) ↦ compositeNonsmoothChi h f x d)
      (Metric.closedBall 0 t) dStar) :
    compositeNonsmoothPsi h f t x = compositeNonsmoothChi h f x dStar := by
  have hgreatest :
      IsGreatest
        (((fun d : EuclideanSpace ℝ (Fin n) ↦ compositeNonsmoothChi h f x d) '' Metric.closedBall 0 t))
        (compositeNonsmoothChi h f x dStar) := by
    refine ⟨⟨dStar, hdStar, rfl⟩, ?_⟩
    intro r hr
    rcases hr with ⟨d, hd, rfl⟩
    exact (isMaxOn_iff.mp hmax) d hd
  -- The compact maximizer identifies the `sSup` value with its attained image value.
  rw [compositeNonsmoothPsi_eq_sSup_image_closedBall h f x ht]
  exact hgreatest.csSup_eq

/-- For a globally convex outer function and t ≥ 0, ψ_t(x) bounds the model decrease
of each step in the closed ball of radius t about zero. -/
theorem compositeNonsmoothChi_le_compositeNonsmoothPsi_of_mem_closedBall
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (hd : d ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t)
    (ht : 0 ≤ t)
    (h_convex : ConvexOn ℝ Set.univ h) :
    compositeNonsmoothChi h f x d ≤ compositeNonsmoothPsi h f t x := by
  rcases exists_isMaxOn_compositeNonsmoothChi_closedBall h f x ht h_convex with
    ⟨dStar, hdStar, hmax⟩
  rw [compositeNonsmoothPsi_eq_compositeNonsmoothChi_of_isMaxOn_closedBall
    h f x ht hdStar hmax]
  -- Compare the chosen feasible direction against the exact maximizer on the same closed ball.
  exact (isMaxOn_iff.mp hmax) d hd

/-- Global convexity of the outer function bounds the model decrease χ(x, d)
above by −DF(x, d). -/
theorem compositeNonsmoothChi_le_neg_compositeNonsmoothDF
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n))
    (h_convex : ConvexOn ℝ Set.univ h) :
    compositeNonsmoothChi h f x d ≤ -compositeNonsmoothDF h f x d := by
  let v : EuclideanSpace ℝ (Fin m) := (fderiv ℝ f x) d
  have h_outer_local : LocallyLipschitzAt h (f x) :=
    convexOn_univ_locallyLipschitzAt h (f x) h_convex
  have h_secant :
      oneSidedDirectionalDeriv h (f x) v ≤
        (h (f x + (1 : ℝ) • v) - h (f x)) / (1 : ℝ) := by
    -- Evaluate the convex secant inequality at the unit time parameter.
    simpa [v] using
      oneSidedDirectionalDeriv_le_secant_along_ray_of_convexOn h (f x) v h_convex zero_lt_one
  have h_df_le :
      compositeNonsmoothDF h f x d ≤ h (f x + v) - h (f x) := by
    calc
      compositeNonsmoothDF h f x d = oneSidedDirectionalDeriv h (f x) v := by
        rw [compositeNonsmoothDF_eq_clarkeDirectionalDerivReal h f x d h_convex,
          clarkeDirectionalDerivReal_eq_oneSided_of_convexOn
            h (f x) v h_convex h_outer_local]
      _ ≤ (h (f x + (1 : ℝ) • v) - h (f x)) / (1 : ℝ) := h_secant
      _ = h (f x + v) - h (f x) := by simp
  -- After the secant bound is in place, the remaining step is linear arithmetic on real numbers.
  have hineq :
      h (f x) - h (f x + v) ≤ -compositeNonsmoothDF h f x d := by
    linarith
  rw [compositeNonsmoothChi_eq_sub_fderiv]
  simpa [v] using hineq

/-- For a globally convex outer function and a C¹ inner map f, χ(x, d) is jointly
continuous in the base point x and direction d. -/
theorem continuous_compositeNonsmoothChi_uncurry
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h_contDiff : ContDiff ℝ 1 f)
    (h_convex : ConvexOn ℝ Set.univ h) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ compositeNonsmoothChi h f p.1 p.2) := by
  have h_cont : Continuous h := by
    -- A convex function on the whole finite-dimensional space is continuous everywhere.
    rw [continuous_iff_continuousAt]
    intro y
    simpa [continuousWithinAt_univ] using (h_convex.continuousOn isOpen_univ y (by simp))
  have hf_cont : Continuous f := h_contDiff.continuous
  have h_base : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ h (f p.1)) :=
    h_cont.comp (hf_cont.comp continuous_fst)
  have h_step :
      Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (fderiv ℝ f p.1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) p.2) :=
    h_contDiff.continuous_fderiv_apply one_ne_zero
  have h_shift : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ h (f p.1 + (fderiv ℝ f p.1) p.2)) :=
    h_cont.comp ((hf_cont.comp continuous_fst).add h_step)
  have h_model :
      Continuous
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ h (f p.1) - h (f p.1 + (fderiv ℝ f p.1) p.2)) :=
    h_base.sub h_shift
  -- Rewrite `χ` to its derivative normal form and reuse the continuity of the model expression.
  convert h_model using 1
  ext p
  rw [compositeNonsmoothChi_eq_sub_fderiv]

/-- For a globally convex outer function and fixed x, the model decrease χ(x, d)
is concave in d. -/
theorem compositeNonsmoothChi_concaveOn
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (h_convex : ConvexOn ℝ Set.univ h) :
    ConcaveOn ℝ Set.univ (fun d : EuclideanSpace ℝ (Fin n) ↦ compositeNonsmoothChi h f x d) := by
  refine ⟨convex_univ, ?_⟩
  intro d₁ _ d₂ _ a b ha hb hab
  -- Apply outer convexity to the affine images of the two steps.
  have hconv :
      h (f x + (fderiv ℝ f x) (a • d₁ + b • d₂)) ≤
        a * h (f x + (fderiv ℝ f x) d₁) + b * h (f x + (fderiv ℝ f x) d₂) := by
    rw [compositeNonsmoothAffineStep_convexCombination f x d₁ d₂ hab]
    exact h_convex.2 (by simp) (by simp) ha hb hab
  have hineq :
      a * (h (f x) - h (f x + (fderiv ℝ f x) d₁)) +
          b * (h (f x) - h (f x + (fderiv ℝ f x) d₂)) ≤
        h (f x) - h (f x + (fderiv ℝ f x) (a • d₁ + b • d₂)) := by
    calc
      a * (h (f x) - h (f x + (fderiv ℝ f x) d₁)) +
          b * (h (f x) - h (f x + (fderiv ℝ f x) d₂))
        = ((a + b) * h (f x)) -
            (a * h (f x + (fderiv ℝ f x) d₁) +
              b * h (f x + (fderiv ℝ f x) d₂)) := by ring
      _ = h (f x) -
            (a * h (f x + (fderiv ℝ f x) d₁) +
              b * h (f x + (fderiv ℝ f x) d₂)) := by
            rw [hab]
            ring
      _ ≤ h (f x) - h (f x + (fderiv ℝ f x) (a • d₁ + b • d₂)) := by
            linarith
  change a * compositeNonsmoothChi h f x d₁ + b * compositeNonsmoothChi h f x d₂ ≤
    compositeNonsmoothChi h f x (a • d₁ + b • d₂)
  rw [compositeNonsmoothChi_eq_sub_fderiv, compositeNonsmoothChi_eq_sub_fderiv,
    compositeNonsmoothChi_eq_sub_fderiv, map_add, map_smul, map_smul]
  simpa [smul_eq_mul] using hineq

/-- For a globally convex outer function, the right derivative at zero of
t ↦ χ(x, t • d) equals −DF(x, d). -/
theorem compositeNonsmoothChi_hasRightDirectionalDerivAt_zero
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n))
    (h_convex : ConvexOn ℝ Set.univ h) :
    HasDerivWithinAt
      (fun t : ℝ ↦ compositeNonsmoothChi h f x (t • d))
      (-compositeNonsmoothDF h f x d) (Set.Ici 0) 0 := by
  let v : EuclideanSpace ℝ (Fin m) := (fderiv ℝ f x) d
  have h_outer_local : LocallyLipschitzAt h (f x) :=
    convexOn_univ_locallyLipschitzAt h (f x) h_convex
  have h_ray :
      HasDerivWithinAt
        (fun t : ℝ ↦ h (f x + t • v))
        (oneSidedDirectionalDeriv h (f x) v) (Set.Ici 0) 0 := by
    -- Differentiate the convex scalar ray of the outer function.
    simpa [HasOneSidedDirectionalDerivAt, v] using
      convex_hasOneSidedDirectionalDerivAt_along_ray h (f x) v h_convex
  have h_model :
      HasDerivWithinAt
        (fun t : ℝ ↦ h (f x) - h (f x + t • v))
        (-oneSidedDirectionalDeriv h (f x) v) (Set.Ici 0) 0 :=
    h_ray.const_sub (h (f x))
  -- Rewrite the ray through `χ` and then replace the one-sided derivative by `DF`.
  convert h_model using 1
  · ext t
    rw [compositeNonsmoothChi_ray_eq_sub_fderiv_smul]
  · rw [compositeNonsmoothDF_eq_clarkeDirectionalDerivReal h f x d h_convex,
      clarkeDirectionalDerivReal_eq_oneSided_of_convexOn
        h (f x) v h_convex h_outer_local]

/-- For a globally convex outer function, the maximal affine-model decrease ψ_t(x)
is nonnegative at every radius t ≥ 0. -/
theorem zero_le_compositeNonsmoothPsi
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t)
    (h_convex : ConvexOn ℝ Set.univ h) :
    0 ≤ compositeNonsmoothPsi h f t x := by
  rcases exists_isMaxOn_compositeNonsmoothChi_closedBall h f x ht h_convex with
    ⟨dStar, hdStar, hmax⟩
  have hgreatest :
      IsGreatest (compositeNonsmoothPsiValueSet h f x t) (compositeNonsmoothChi h f x dStar) := by
    refine ⟨?_, ?_⟩
    · -- The maximizing direction contributes its `χ`-value to the source value set.
      exact ⟨dStar, by simpa [Metric.mem_closedBall] using hdStar, rfl⟩
    · intro r hr
      rcases hr with ⟨d, hd, rfl⟩
      -- Any feasible direction lies in the closed ball where `dStar` is maximizing.
      exact (isMaxOn_iff.mp hmax) d (by simpa [Metric.mem_closedBall] using hd)
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) t := by
    simpa [Metric.mem_closedBall] using ht
  have hzero :
      compositeNonsmoothChi h f x (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
    -- The zero step leaves the outer function unchanged.
    simp
  have h_nonneg :
      0 ≤ compositeNonsmoothChi h f x dStar := by
    -- Compare the maximizer against the always-feasible zero step.
    have := (isMaxOn_iff.mp hmax) 0 hzero_mem
    simpa [hzero] using this
  have hpsi :
      compositeNonsmoothPsi h f t x = compositeNonsmoothChi h f x dStar := by
    simpa [compositeNonsmoothPsi_eq_sSup] using hgreatest.csSup_eq
  rw [hpsi]
  exact h_nonneg

/-- For a globally convex outer function, the unit-radius decrease ψ₁(x) vanishes
exactly when DF(x, d) is nonnegative in every direction d. -/
theorem compositeNonsmoothPsi_one_eq_zero_iff_stationaryCondition
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (h_convex : ConvexOn ℝ Set.univ h) :
    compositeNonsmoothPsi h f 1 x = 0 ↔ ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ compositeNonsmoothDF h f x d := by
  constructor
  · intro hpsi1 d
    let a : ℝ := max 1 ‖d‖
    let u : EuclideanSpace ℝ (Fin n) := a⁻¹ • d
    have ha_pos : 0 < a := by
      exact lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖d‖)
    have ha_nonneg : 0 ≤ a := ha_pos.le
    have hu_mem :
        u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      have hnormu : ‖u‖ ≤ 1 := by
        have : ‖a⁻¹ • d‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha_nonneg), inv_eq_one_div]
          have hd_le_a : ‖d‖ ≤ a := by
            exact le_max_right 1 ‖d‖
          have hd_le_a' : ‖d‖ ≤ (1 : ℝ) * a := by
            simpa using hd_le_a
          have hdiv : ‖d‖ / a ≤ 1 := (div_le_iff₀ ha_pos).2 hd_le_a'
          simpa [div_eq_mul_inv, mul_comm] using hdiv
        simpa [u] using this
      simpa [Metric.mem_closedBall] using hnormu
    have h_unit_nonneg : 0 ≤ compositeNonsmoothDF h f x u := by
      by_contra hneg
      have hneg' : compositeNonsmoothDF h f x u < 0 := lt_of_not_ge hneg
      let g : ℝ → ℝ := fun t ↦ 0 - compositeNonsmoothChi h f x (t • u)
      have hderiv_neg :
          HasDerivWithinAt g (compositeNonsmoothDF h f x u) (Set.Ici 0) 0 := by
        simpa only [g, neg_neg] using
          (compositeNonsmoothChi_hasRightDirectionalDerivAt_zero h f x u h_convex).const_sub 0
      have hslope :
          ∃ᶠ z in nhdsWithin (0 : ℝ) (Set.Ioi 0), slope g 0 z < 0 :=
        hderiv_neg.liminf_right_slope_le hneg'
      have hposSet : Set.Ioi (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := self_mem_nhdsWithin
      have hltOne :
          Set.Iio (1 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
        refine Filter.mem_of_superset
          (inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Iio_mem_nhds zero_lt_one)) ?_
        intro z hz
        exact hz.2
      rcases ((hslope.and_eventually hposSet).and_eventually hltOne).exists with
        ⟨z, hz, hzLtOne⟩
      rcases hz with ⟨hzSlope, hzPosSet⟩
      have hz_pos : 0 < z := hzPosSet
      have hz_lt_one : z < 1 := hzLtOne
      have hz_mem :
          z • u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        have hnormzu : ‖z • u‖ ≤ 1 := by
          calc
            ‖z • u‖ = z * ‖u‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hz_pos]
            _ ≤ z * 1 := by gcongr; simpa [Metric.mem_closedBall] using hu_mem
            _ ≤ 1 := by nlinarith
        simpa [Metric.mem_closedBall] using hnormzu
      have hchi_le_zero : compositeNonsmoothChi h f x (z • u) ≤ 0 := by
        -- The unit-ball hypothesis `ψ₁ = 0` bounds every feasible ray point from above.
        have hfeasible :
            compositeNonsmoothChi h f x (z • u) ≤ compositeNonsmoothPsi h f 1 x :=
          compositeNonsmoothChi_le_compositeNonsmoothPsi_of_mem_closedBall
            h f x (z • u) hz_mem zero_le_one h_convex
        linarith [hfeasible, hpsi1]
      have hg_nonneg : 0 ≤ g z := sub_nonneg.mpr hchi_le_zero
      have hslope_nonneg : 0 ≤ slope g 0 z := by
        have hg0 : g 0 = 0 := by
          simp [g]
        rw [slope_def_field, hg0, sub_zero]
        exact div_nonneg hg_nonneg (sub_nonneg.mpr hz_pos.le)
      linarith
    have hd_recover : a • u = d := by
      -- Recover the original direction from the normalized unit-ball direction.
      calc
        a • u = a • (a⁻¹ • d) := by rfl
        _ = (a * a⁻¹) • d := by rw [smul_smul]
        _ = d := by
          rw [mul_inv_cancel₀ ha_pos.ne', one_smul]
    have hhom :
        compositeNonsmoothDF h f x (a • u) =
          a * compositeNonsmoothDF h f x u :=
      compositeNonsmoothDF_smul_nonneg h f x u h_convex ha_nonneg
    -- Positive homogeneity transfers the unit-ball nonnegativity back to the original direction.
    have : 0 ≤ compositeNonsmoothDF h f x (a • u) := by
      rw [hhom]
      exact mul_nonneg ha_nonneg h_unit_nonneg
    simpa only [hd_recover] using this
  · intro h_nonneg
    rcases exists_isMaxOn_compositeNonsmoothChi_closedBall h f x zero_le_one h_convex with
      ⟨dStar, hdStar, hmax⟩
    have h_upper :
        compositeNonsmoothPsi h f 1 x ≤ 0 := by
      rw [compositeNonsmoothPsi_eq_compositeNonsmoothChi_of_isMaxOn_closedBall
        h f x zero_le_one hdStar hmax]
      exact
        (compositeNonsmoothChi_le_neg_compositeNonsmoothDF h f x dStar h_convex).trans
          (by linarith [h_nonneg dStar])
    exact le_antisymm h_upper (zero_le_compositeNonsmoothPsi h f x zero_le_one h_convex)

/-- For a globally convex outer function and fixed x, the model decrease ψ_t(x)
is concave in the nonnegative radius t. -/
theorem compositeNonsmoothPsi_concaveOn
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (h_convex : ConvexOn ℝ Set.univ h) :
    ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ compositeNonsmoothPsi h f t x) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  have ht₁_nonneg : 0 ≤ t₁ := ht₁
  have ht₂_nonneg : 0 ≤ t₂ := ht₂
  rcases exists_isMaxOn_compositeNonsmoothChi_closedBall h f x ht₁_nonneg h_convex with
    ⟨d₁, hd₁, hmax₁⟩
  rcases exists_isMaxOn_compositeNonsmoothChi_closedBall h f x ht₂_nonneg h_convex with
    ⟨d₂, hd₂, hmax₂⟩
  have hcombo_nonneg : 0 ≤ a * t₁ + b * t₂ := by
    nlinarith [ht₁_nonneg, ht₂_nonneg]
  have hd₁_norm : ‖d₁‖ ≤ t₁ := by
    simpa [Metric.mem_closedBall] using hd₁
  have hd₂_norm : ‖d₂‖ ≤ t₂ := by
    simpa [Metric.mem_closedBall] using hd₂
  have hcombo_mem :
      a • d₁ + b • d₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (a * t₁ + b * t₂) := by
    have hnorm :
        ‖a • d₁ + b • d₂‖ ≤ a * t₁ + b * t₂ := by
      calc
        ‖a • d₁ + b • d₂‖ ≤ ‖a • d₁‖ + ‖b • d₂‖ := norm_add_le _ _
        _ = a * ‖d₁‖ + b * ‖d₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * t₁ + b * t₂ := by
              nlinarith
    simpa [Metric.mem_closedBall] using hnorm
  have hchi_combo :
      a * compositeNonsmoothChi h f x d₁ + b * compositeNonsmoothChi h f x d₂ ≤
        compositeNonsmoothChi h f x (a • d₁ + b • d₂) := by
    -- Concavity of `χ` controls the convex combination of the maximizing directions.
    simpa [smul_eq_mul] using
      (compositeNonsmoothChi_concaveOn h f x h_convex).2 (by simp) (by simp) ha hb hab
  have hpsi_combo :
      compositeNonsmoothChi h f x (a • d₁ + b • d₂) ≤
        compositeNonsmoothPsi h f (a * t₁ + b * t₂) x :=
    compositeNonsmoothChi_le_compositeNonsmoothPsi_of_mem_closedBall
      h f x (a • d₁ + b • d₂) hcombo_mem hcombo_nonneg h_convex
  -- Exact maximizers identify the endpoint `ψ` values with the corresponding `χ` values.
  have hineq :
      a * compositeNonsmoothPsi h f t₁ x + b * compositeNonsmoothPsi h f t₂ x ≤
        compositeNonsmoothPsi h f (a * t₁ + b * t₂) x := by
    calc
    a * compositeNonsmoothPsi h f t₁ x + b * compositeNonsmoothPsi h f t₂ x
      = a * compositeNonsmoothChi h f x d₁ + b * compositeNonsmoothChi h f x d₂ := by
          rw [compositeNonsmoothPsi_eq_compositeNonsmoothChi_of_isMaxOn_closedBall
              h f x ht₁_nonneg hd₁ hmax₁,
            compositeNonsmoothPsi_eq_compositeNonsmoothChi_of_isMaxOn_closedBall
              h f x ht₂_nonneg hd₂ hmax₂]
    _ ≤ compositeNonsmoothChi h f x (a • d₁ + b • d₂) := hchi_combo
    _ ≤ compositeNonsmoothPsi h f (a * t₁ + b * t₂) x := hpsi_combo
  simpa [smul_eq_mul] using hineq

/-- For a globally convex outer function, a C¹ inner map f, and a fixed radius
t ≥ 0, the supremum model decrease ψ_t(x) is continuous in x. -/
theorem continuous_compositeNonsmoothPsi
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {t : ℝ} (ht : 0 ≤ t)
    (h_contDiff : ContDiff ℝ 1 f)
    (h_convex : ConvexOn ℝ Set.univ h) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ compositeNonsmoothPsi h f t x) := by
  have h_sup :
      Continuous
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          sSup ((fun d : EuclideanSpace ℝ (Fin n) ↦ compositeNonsmoothChi h f x d) '' Metric.closedBall 0 t)) := by
    -- View `χ` as a jointly continuous two-variable function and apply compact `sSup` continuity.
    simpa using
      (isCompact_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := t)).continuous_sSup
        (f := fun x (d : EuclideanSpace ℝ (Fin n)) ↦ compositeNonsmoothChi h f x d)
        (continuous_compositeNonsmoothChi_uncurry h f h_contDiff h_convex)
  -- Rewrite `ψ_t` to the closed-ball `sSup` interface on the fixed compact parameter set.
  convert h_sup using 1
  ext x
  rw [compositeNonsmoothPsi_eq_sSup_image_closedBall h f x ht]

/-- For a globally convex outer function, χ is concave in the step and its right
ray derivative at zero is −DF. The supremum decrease ψ is nonnegative and concave in the
nonnegative radius. It vanishes at unit radius exactly when DF is nonnegative in every
direction. At each fixed nonnegative radius, ψ is continuous in the base point if f is C¹. -/
theorem compositeNonsmoothChiPsiBasicProperties
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h_convex : ConvexOn ℝ Set.univ h) :
    (∀ x : EuclideanSpace ℝ (Fin n),
      ConcaveOn ℝ Set.univ (fun d : EuclideanSpace ℝ (Fin n) ↦ compositeNonsmoothChi h f x d)) ∧
    (∀ x d : EuclideanSpace ℝ (Fin n),
      HasDerivWithinAt
        (fun t : ℝ ↦ compositeNonsmoothChi h f x (t • d))
        (-compositeNonsmoothDF h f x d) (Set.Ici 0) 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), ∀ {t : ℝ}, 0 ≤ t → 0 ≤ compositeNonsmoothPsi h f t x) ∧
    (∀ x : EuclideanSpace ℝ (Fin n),
      compositeNonsmoothPsi h f 1 x = 0 ↔
        ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ compositeNonsmoothDF h f x d) ∧
    (∀ x : EuclideanSpace ℝ (Fin n),
      ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ compositeNonsmoothPsi h f t x)) ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ _ : ContDiff ℝ 1 f,
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ compositeNonsmoothPsi h f t x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact compositeNonsmoothChi_concaveOn h f x h_convex
  · intro x d
    exact compositeNonsmoothChi_hasRightDirectionalDerivAt_zero h f x d h_convex
  · intro x t ht
    exact zero_le_compositeNonsmoothPsi h f x ht h_convex
  · intro x
    exact compositeNonsmoothPsi_one_eq_zero_iff_stationaryCondition h f x h_convex
  · intro x
    exact compositeNonsmoothPsi_concaveOn h f x h_convex
  · intro t ht h_contDiff
    exact continuous_compositeNonsmoothPsi h f ht h_contDiff h_convex
