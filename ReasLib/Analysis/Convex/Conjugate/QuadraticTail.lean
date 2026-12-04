/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/README.md (formalization contributor).
-/

module

public import ReasLib.Analysis.Calculus.ContDiff.GlobalInverse
public import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix
public import ReasLib.Analysis.Convex.Conjugate.GradientInverse
public import ReasLib.Analysis.Convex.HessianLowerBound
public import ReasLib.Analysis.InnerProductSpace.Quadratic
public import ReasLib.Analysis.Matrix.InverseBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Order.Filter.Extr

/-!
# Fenchel conjugates of perturbations of a quadratic

A smooth Euclidean potential whose Hessian stays within operator-norm
distance `θ < 1` of the identity has a globally invertible gradient. The
conjugate gradient is the inverse map, and the conjugate Hessian at each
dual point is the inverse primal Hessian at the corresponding primal point.
The reciprocal Hessian bounds give strong convexity of modulus
`1 / (1 + θ)`. If the primal potential agrees with the standard quadratic
outside a compact set, the conjugate agrees with it off the support of the
primal perturbation. The module also records the minimizer and Hessian
normalizations at the origin.
-/

public section

open scoped ContDiff Gradient InnerProductSpace Manifold Matrix.Norms.L2Operator MatrixOrder NNReal Topology

open InnerProductSpace

namespace ConvexAnalysis.QuadraticTail

/-- The gradient of a real-valued function on Euclidean space has the same
regularity at orders at least C∞. -/
private lemma contDiff_gradient {n : ℕ} {r : ℕ∞ω} (hr : ∞ ≤ r)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (hH : ContDiff ℝ r H) : ContDiff ℝ r (gradient H) := by
  -- Express the gradient through the Fréchet derivative and the Riesz equivalence.
  have hGradientFormula :
      gradient H = fun x ↦ (toDual ℝ _).symm (fderiv ℝ H x) := by
    funext x
    rfl
  have hOrder : r + 1 ≤ r := by
    cases r using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      have hm : m = ⊤ := le_antisymm le_top (WithTop.coe_le_coe.mp hr)
      subst m
      simp
  rw [hGradientFormula]
  exact (toDual ℝ _).symm.contDiff.comp
    (ContDiff.fderiv_right hH (m := r) hOrder)

/-- A uniform bound on the difference of the Hessian from the identity bounds the
Lipschitz constant of the gradient minus the identity. -/
private lemma gradient_approximates_identity {n : ℕ} {r : ℕ∞ω} (hr : ∞ ≤ r)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (hH : ContDiff ℝ r H) (c : ℝ≥0)
    (hClose : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ c) :
    ApproximatesLinearOn (gradient H)
      (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) Set.univ c := by
  -- Apply the mean-value estimate to the difference from the identity.
  rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith,
    lipschitzOnWith_univ]
  have hGradientSmooth := contDiff_gradient hr H hH
  have hDifferenceSmooth := hGradientSmooth.sub contDiff_id
  have h_zero_lt_infty : (0 : ℕ∞ω) < ∞ := by simp
  have hr_ne_zero : r ≠ 0 := (h_zero_lt_infty.trans_le hr).ne'
  refine lipschitzWith_of_nnnorm_fderiv_le
    (hDifferenceSmooth.differentiable hr_ne_zero) (fun z ↦ ?_)
  rw [fderiv_sub (hGradientSmooth.differentiable hr_ne_zero).differentiableAt
    (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).differentiableAt,
    ContinuousLinearMap.fderiv, ← ConvexAnalysis.toEuclideanCLM_hessian,
    ← map_one (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] _), ← map_sub]
  exact_mod_cast (show
      ‖(Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] _)
        (ConvexAnalysis.hessian H z - 1)‖ ≤ (c : ℝ) by
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact hClose z)

/-- The gradient is bijective under a Hessian distance bound below one, and its
inverse retains the regularity of the potential at orders at least C∞. -/
private lemma gradient_inverse_regular {n : ℕ} {r : ℕ∞ω} (hr : ∞ ≤ r)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (theta : ℝ)
    (hH : ContDiff ℝ r H)
    (hClose : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ theta)
    (hTheta : theta < 1) :
    Function.Bijective (gradient H) ∧
      ContDiff ℝ r (Function.invFun (gradient H)) := by
  have hThetaNonneg : 0 ≤ theta :=
    (norm_nonneg (ConvexAnalysis.hessian H 0 - 1)).trans (hClose 0)
  let c : ℝ≥0 := ⟨theta, hThetaNonneg⟩
  have hCloseC : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ (c : ℝ) := hClose
  have hApprox := gradient_approximates_identity hr H hH c hCloseC
  have hc : (c : ℝ) < 1 := hTheta
  obtain ⟨e, he, hInverseSmooth⟩ := ApproximatesLinearOn.exists_diffeomorph_of_identity hr
    (gradient H) c (contDiff_gradient hr H hH) hApprox hc
  have hEFun : (e : _ → _) = gradient H := funext he
  have hBij : Function.Bijective (gradient H) := by
    rw [← hEFun]
    exact e.bijective
  have hRightInverse : Function.RightInverse (e.symm : _ → _) (gradient H) := by
    intro x
    rw [← he (e.symm x)]
    exact e.apply_symm_apply x
  have hInvFun : Function.invFun (gradient H) = (e.symm : _ → _) :=
    Function.invFun_eq_of_injective_of_rightInverse hBij.1 hRightInverse
  refine ⟨hBij, ?_⟩
  rw [hInvFun]
  exact hInverseSmooth

/-- A smooth potential with Hessian uniformly within distance less than one of the
identity has a convex conjugate of the same regularity at orders at least C∞. -/
private lemma contDiff_conjugate_of_regular {n : ℕ} {r : ℕ∞ω} (hr : ∞ ≤ r)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (theta : ℝ)
    (hH : ContDiff ℝ r H)
    (hClose : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ theta)
    (hTheta : theta < 1) : ContDiff ℝ r (ConvexAnalysis.conjugate H) := by
  have hThetaNonneg : 0 ≤ theta :=
    (norm_nonneg (ConvexAnalysis.hessian H 0 - 1)).trans (hClose 0)
  let c : ℝ≥0 := ⟨theta, hThetaNonneg⟩
  have hApprox := gradient_approximates_identity hr H hH c hClose
  have hc : (c : ℝ) < 1 := hTheta
  have h_zero_lt_infty : (0 : ℕ∞ω) < ∞ := by simp
  have hr_ne_zero : r ≠ 0 := (h_zero_lt_infty.trans_le hr).ne'
  obtain ⟨hBij, hInverseSmooth⟩ := gradient_inverse_regular hr H theta hH hClose hTheta
  have hFormula : ConvexAnalysis.conjugate H = fun x ↦
      ⟪x, Function.invFun (gradient H) x⟫_ℝ - H (Function.invFun (gradient H) x) := by
    funext x
    exact ConvexAnalysis.conjugate_eq_inner_inv_gradient H c
      (hH.differentiable hr_ne_zero) hApprox hc hBij x
  rw [hFormula]
  exact (contDiff_id.inner ℝ hInverseSmooth).sub (hH.comp hInverseSmooth)

/-- If the Hessian stays within distance less than one of the identity, the gradient
of the smooth conjugate equals the inverse of the original gradient. -/
private lemma gradient_conjugate_of_regular {n : ℕ} {r : ℕ∞ω} (hr : ∞ ≤ r)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (theta : ℝ)
    (hH : ContDiff ℝ r H)
    (hClose : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ theta)
    (hTheta : theta < 1) :
    gradient (ConvexAnalysis.conjugate H) = Function.invFun (gradient H) := by
  have hThetaNonneg : 0 ≤ theta :=
    (norm_nonneg (ConvexAnalysis.hessian H 0 - 1)).trans (hClose 0)
  let c : ℝ≥0 := ⟨theta, hThetaNonneg⟩
  have hApprox := gradient_approximates_identity hr H hH c hClose
  have hc : (c : ℝ) < 1 := hTheta
  have hInverseData := gradient_inverse_regular hr H theta hH hClose hTheta
  have h_zero_lt_infty : (0 : ℕ∞ω) < ∞ := by simp
  have hr_ne_zero : r ≠ 0 := (h_zero_lt_infty.trans_le hr).ne'
  exact gradient_eq fun x ↦
    ConvexAnalysis.hasGradientAt_conjugate_of_approximates_identity H c
      (hH.differentiable hr_ne_zero) hApprox hc hInverseData.1
      (hInverseData.2.differentiable hr_ne_zero) x

/-- The Hessian of a smooth conjugate is the inverse original Hessian at the inverse
gradient point. -/
private lemma hessian_conjugate_of_regular {n : ℕ} {r : ℕ∞ω} (hr : ∞ ≤ r)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (theta : ℝ)
    (hH : ContDiff ℝ r H)
    (hClose : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ theta)
    (hTheta : theta < 1) (x : EuclideanSpace ℝ (Fin n)) :
    ConvexAnalysis.hessian (ConvexAnalysis.conjugate H) x =
      (ConvexAnalysis.hessian H (Function.invFun (gradient H) x))⁻¹ := by
  let g := Function.invFun (gradient H)
  let A := ConvexAnalysis.hessian H (g x)
  let B := ConvexAnalysis.hessian (ConvexAnalysis.conjugate H) x
  have hInverseData := gradient_inverse_regular hr H theta hH hClose hTheta
  have hBij : Function.Bijective (gradient H) := hInverseData.1
  have h_zero_lt_infty : (0 : ℕ∞ω) < ∞ := by simp
  have hr_ne_zero : r ≠ 0 := (h_zero_lt_infty.trans_le hr).ne'
  have hGradientDiff : Differentiable ℝ (gradient H) :=
    (contDiff_gradient hr H hH).differentiable hr_ne_zero
  have hgDiff : Differentiable ℝ g := hInverseData.2.differentiable hr_ne_zero
  have hGradientG (y : EuclideanSpace ℝ (Fin n)) : gradient H (g y) = y :=
    Function.rightInverse_invFun hBij.2 y
  have hGGradient (y : EuclideanSpace ℝ (Fin n)) : g (gradient H y) = y :=
    Function.leftInverse_invFun hBij.1 y
  have hDerivMulRight : fderiv ℝ (gradient H) (g x) * fderiv ℝ g x = 1 := by
    have hChain := fderiv_comp (𝕜 := ℝ) (f := g) (g := gradient H) (x := x)
      hGradientDiff.differentiableAt hgDiff.differentiableAt
    have hComp : gradient H ∘ g = id := funext hGradientG
    calc
      fderiv ℝ (gradient H) (g x) * fderiv ℝ g x =
          (fderiv ℝ (gradient H) (g x)).comp (fderiv ℝ g x) :=
        ContinuousLinearMap.mul_def _ _
      _ = fderiv ℝ (gradient H ∘ g) x := hChain.symm
      _ = fderiv ℝ id x := congrArg (fun k ↦ fderiv ℝ k x) hComp
      _ = 1 := fderiv_id
  have hDerivMulLeft : fderiv ℝ g x * fderiv ℝ (gradient H) (g x) = 1 := by
    have hChain := fderiv_comp (𝕜 := ℝ) (f := gradient H) (g := g) (x := g x)
      hgDiff.differentiableAt hGradientDiff.differentiableAt
    have hComp : g ∘ gradient H = id := funext hGGradient
    calc
      fderiv ℝ g x * fderiv ℝ (gradient H) (g x) =
          (fderiv ℝ g x).comp (fderiv ℝ (gradient H) (g x)) :=
        ContinuousLinearMap.mul_def _ _
      _ = (fderiv ℝ g (gradient H (g x))).comp
          (fderiv ℝ (gradient H) (g x)) := by rw [hGradientG]
      _ = fderiv ℝ (g ∘ gradient H) (g x) := hChain.symm
      _ = fderiv ℝ id (g x) := congrArg (fun k ↦ fderiv ℝ k (g x)) hComp
      _ = 1 := fderiv_id
  have hGradientConjugate : gradient (ConvexAnalysis.conjugate H) = g :=
    gradient_conjugate_of_regular hr H theta hH hClose hTheta
  have hToA :
      (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] _) A =
        fderiv ℝ (gradient H) (g x) := by
    dsimp only [A]
    exact ConvexAnalysis.toEuclideanCLM_hessian H (g x)
  have hToB :
      (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] _) B =
        fderiv ℝ g x := by
    calc
      (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] _) B =
          fderiv ℝ (gradient (ConvexAnalysis.conjugate H)) x := by
        dsimp only [B]
        exact ConvexAnalysis.toEuclideanCLM_hessian (ConvexAnalysis.conjugate H) x
      _ = fderiv ℝ g x := congrArg (fun k ↦ fderiv ℝ k x) hGradientConjugate
  have hAB : A * B = 1 := by
    apply (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] _).injective
    calc
      _ = (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] _) A *
          (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] _) B := map_mul _ A B
      _ = fderiv ℝ (gradient H) (g x) * fderiv ℝ g x :=
        congrArg₂ (fun P Q ↦ P * Q) hToA hToB
      _ = 1 := hDerivMulRight
      _ = (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] _) 1 := (map_one _).symm
  have hBA : B * A = 1 := by
    apply (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] _).injective
    calc
      _ = (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] _) B *
          (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] _) A := map_mul _ B A
      _ = fderiv ℝ g x * fderiv ℝ (gradient H) (g x) :=
        congrArg₂ (fun P Q ↦ P * Q) hToB hToA
      _ = 1 := hDerivMulLeft
      _ = (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] _) 1 := (map_one _).symm
  have hAUnit : IsUnit A := ⟨⟨A, B, hAB, hBA⟩, rfl⟩
  have hADet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hAUnit
  change B = A⁻¹
  calc
    B = B * 1 := (mul_one B).symm
    _ = B * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hADet]
    _ = (B * A) * A⁻¹ := by rw [Matrix.mul_assoc]
    _ = A⁻¹ := by rw [hBA, one_mul]

/-- The smooth conjugate Hessian lies in the reciprocal Loewner interval. -/
private lemma hessian_mem_Icc_of_regular {n : ℕ} {r : ℕ∞ω} (hr : ∞ ≤ r)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (theta : ℝ)
    (hH : ContDiff ℝ r H)
    (hClose : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ theta)
    (hTheta : theta < 1) (x : EuclideanSpace ℝ (Fin n)) :
    ConvexAnalysis.hessian (ConvexAnalysis.conjugate H) x ∈
      Set.Icc ((1 / (1 + theta) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((1 / (1 - theta) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hThetaNonneg : 0 ≤ theta :=
    (norm_nonneg (ConvexAnalysis.hessian H 0 - 1)).trans (hClose 0)
  let z := Function.invFun (gradient H) x
  have hTwo : (2 : ℕ∞ω) ≤ r :=
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)).trans hr
  have hHermitian : (ConvexAnalysis.hessian H z).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (ConvexAnalysis.hessian_isSymm
      (hH.of_le hTwo).contDiffAt)
  have hBounds := Matrix.nonsing_inv_mem_Icc_of_norm_sub_one_le (θ := theta)
    (ConvexAnalysis.hessian H z) hHermitian
    hThetaNonneg hTheta (hClose z)
  rw [hessian_conjugate_of_regular hr H theta hH hClose hTheta x]
  exact hBounds

/-- The smooth conjugate Hessian differs from the identity by at most
`theta / (1 - theta)`. -/
private lemma norm_hessian_sub_one_le_of_regular {n : ℕ} {r : ℕ∞ω} (hr : ∞ ≤ r)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (theta : ℝ)
    (hH : ContDiff ℝ r H)
    (hClose : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ theta)
    (hTheta : theta < 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖ConvexAnalysis.hessian (ConvexAnalysis.conjugate H) x - 1‖ ≤
      theta / (1 - theta) := by
  let z := Function.invFun (gradient H) x
  have hBound := Matrix.norm_nonsing_inv_sub_one_le (θ := theta)
    (ConvexAnalysis.hessian H z) hTheta (hClose z)
  rw [hessian_conjugate_of_regular hr H theta hH hClose hTheta x]
  exact hBound

/-- The quadratic tail of the smooth conjugate retains the regularity of the potential. -/
private lemma contDiff_conjugate_sub_standardQuadratic_of_regular {n : ℕ} {r : ℕ∞ω} (hr : ∞ ≤ r)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (theta : ℝ)
    (hH : ContDiff ℝ r H)
    (hClose : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ theta)
    (hTheta : theta < 1) :
    ContDiff ℝ r (ConvexAnalysis.conjugate H -
      (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ)) := by
  have hStandardFormula :
      (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ) =
        fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    funext x
    exact standardQuadratic_apply x
  have hStandard : ContDiff ℝ r
      (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [hStandardFormula]
    exact contDiff_const.mul (contDiff_norm_sq ℝ)
  exact (contDiff_conjugate_of_regular hr H theta hH hClose hTheta).sub hStandard

/-- The gradient of the standard quadratic is the identity map. -/
private lemma gradient_standardQuadratic {n : ℕ} :
    gradient (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ) = id := by
  -- Differentiate the squared norm and cancel the scalar factor `1 / 2`.
  apply gradient_eq
  intro x
  rw [hasGradientAt_iff_hasFDerivAt]
  have h_deriv := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  have h_standard_formula :
      (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ) =
        fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    funext y
    exact standardQuadratic_apply y
  have h_derivative_map :
      (1 / 2 : ℝ) • (2 • (innerSL ℝ) x) =
        (toDual ℝ (EuclideanSpace ℝ (Fin n))) x := by
    ext v
    simp only [smul_apply, innerSL_apply_apply, toDual_apply_apply]
    ring
  rw [h_standard_formula]
  exact h_deriv.congr_fderiv h_derivative_map

/-- Outside the original quadratic tail, the smooth conjugate equals the standard
quadratic. -/
private lemma conjugate_eq_standardQuadratic_of_notMem_tsupport {n : ℕ} {r : ℕ∞ω} (hr : ∞ ≤ r)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (theta : ℝ)
    (hH : ContDiff ℝ r H)
    (hClose : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ theta)
    (hTheta : theta < 1) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ tsupport (H - (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ))) :
    ConvexAnalysis.conjugate H x = standardQuadratic x := by
  have hThetaNonneg : 0 ≤ theta :=
    (norm_nonneg (ConvexAnalysis.hessian H 0 - 1)).trans (hClose 0)
  let c : ℝ≥0 := ⟨theta, hThetaNonneg⟩
  have hApprox := gradient_approximates_identity hr H hH c hClose
  have hc : (c : ℝ) < 1 := hTheta
  have h_zero_lt_infty : (0 : ℕ∞ω) < ∞ := by simp
  have hr_ne_zero : r ≠ 0 := (h_zero_lt_infty.trans_le hr).ne'
  have hTailZero :
      Filter.EventuallyEq (nhds x)
        (H - (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ)) 0 := by
    rwa [← notMem_tsupport_iff_eventuallyEq]
  have hHEqStandard :
      Filter.EventuallyEq (nhds x) H
        (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ) :=
    hTailZero.mono fun y hy ↦ sub_eq_zero.mp hy
  have hGradientX : gradient H x = x := by
    calc
      gradient H x = gradient (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ) x :=
        hHEqStandard.gradient_eq
      _ = x := congrFun (gradient_standardQuadratic (n := n)) x
  have hBij := (gradient_inverse_regular hr H theta hH hClose hTheta).1
  have hInverseX : Function.invFun (gradient H) x = x := by
    apply hBij.1
    rw [Function.rightInverse_invFun hBij.2 x, hGradientX]
  have hValueX : H x = standardQuadratic x := hHEqStandard.self_of_nhds
  rw [ConvexAnalysis.conjugate_eq_inner_inv_gradient H c (hH.differentiable hr_ne_zero) hApprox hc hBij x,
    hInverseX, hValueX, standardQuadratic_apply, real_inner_self_eq_norm_sq]
  ring

/-- The smooth conjugate quadratic tail is supported inside the original tail. -/
private lemma tsupport_conjugate_sub_standardQuadratic_subset_of_regular {n : ℕ} {r : ℕ∞ω} (hr : ∞ ≤ r)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (theta : ℝ)
    (hH : ContDiff ℝ r H)
    (hClose : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ theta)
    (hTheta : theta < 1) :
    tsupport (ConvexAnalysis.conjugate H -
        (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ)) ⊆
      tsupport (H - (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ)) := by
  apply closure_minimal
  · intro x hx
    by_contra hxOriginal
    exact hx (sub_eq_zero.mpr
      (conjugate_eq_standardQuadratic_of_notMem_tsupport hr
        H theta hH hClose hTheta hxOriginal))
  · exact isClosed_closure

/-- A zero original gradient makes the inverse gradient fix the origin. -/
private lemma inv_gradient_zero {n : ℕ} {r : ℕ∞ω} (hr : ∞ ≤ r)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (theta : ℝ)
    (hH : ContDiff ℝ r H)
    (hClose : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ theta)
    (hTheta : theta < 1) (hGradientZero : gradient H 0 = 0) :
    Function.invFun (gradient H) 0 = 0 := by
  have hBij := (gradient_inverse_regular hr H theta hH hClose hTheta).1
  apply hBij.1
  rw [Function.rightInverse_invFun hBij.2 0, hGradientZero]

/-- The origin minimizes the smooth conjugate when the original gradient vanishes
there. -/
private lemma isMinOn_conjugate_zero_of_regular {n : ℕ} {r : ℕ∞ω} (hr : ∞ ≤ r)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (theta : ℝ)
    (hH : ContDiff ℝ r H)
    (hClose : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ theta)
    (hTheta : theta < 1) (hGradientZero : gradient H 0 = 0) :
    IsMinOn (ConvexAnalysis.conjugate H) Set.univ 0 := by
  rw [isMinOn_univ_iff]
  intro x
  have hThetaNonneg : 0 ≤ theta :=
    (norm_nonneg (ConvexAnalysis.hessian H 0 - 1)).trans (hClose 0)
  let c : ℝ≥0 := ⟨theta, hThetaNonneg⟩
  have hApprox := gradient_approximates_identity hr H hH c hClose
  have hc : (c : ℝ) < 1 := hTheta
  have h_zero_lt_infty : (0 : ℕ∞ω) < ∞ := by simp
  have hr_ne_zero : r ≠ 0 := (h_zero_lt_infty.trans_le hr).ne'
  have hBij := (gradient_inverse_regular hr H theta hH hClose hTheta).1
  have hMax :=
    (isGreatest_pairing_sub_at_inv_gradient H c (hH.differentiable hr_ne_zero) hApprox hc hBij x).1
  have hCompetitor :
      ⟪x, (0 : EuclideanSpace ℝ (Fin n))⟫_ℝ - H 0 ≤
        ⟪x, Function.invFun (gradient H) x⟫_ℝ -
          H (Function.invFun (gradient H) x) := hMax.2 ⟨0, rfl⟩
  have hInverseZero := inv_gradient_zero hr H theta hH hClose hTheta hGradientZero
  calc
    ConvexAnalysis.conjugate H 0 =
        ⟪(0 : EuclideanSpace ℝ (Fin n)), Function.invFun (gradient H) 0⟫_ℝ -
          H (Function.invFun (gradient H) 0) :=
      ConvexAnalysis.conjugate_eq_inner_inv_gradient H c (hH.differentiable hr_ne_zero) hApprox hc hBij 0
    _ = -H 0 := by simp [hInverseZero]
    _ = ⟪x, (0 : EuclideanSpace ℝ (Fin n))⟫_ℝ - H 0 := by simp
    _ ≤ ⟪x, Function.invFun (gradient H) x⟫_ℝ -
        H (Function.invFun (gradient H) x) := hCompetitor
    _ = ConvexAnalysis.conjugate H x :=
      (ConvexAnalysis.conjugate_eq_inner_inv_gradient H c (hH.differentiable hr_ne_zero) hApprox hc hBij x).symm

/-- The conjugate of a C∞ potential whose Hessian stays within distance theta < 1 of
the identity is strongly convex with modulus 1 / (1 + theta). -/
theorem strongConvexOn_conjugate {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (theta : ℝ)
    (hH : ContDiff ℝ ∞ H)
    (hClose : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ theta)
    (hTheta : theta < 1) :
    StrongConvexOn Set.univ (1 / (1 + theta)) (ConvexAnalysis.conjugate H) := by
  have hSmoothTwo : ContDiff ℝ 2 (ConvexAnalysis.conjugate H) :=
    (contDiff_conjugate_of_regular le_rfl H theta hH hClose hTheta).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  refine ContDiff.strongConvexOn_of_hessian_lower_bound
    (ConvexAnalysis.conjugate H) (1 / (1 + theta)) hSmoothTwo ?_
  intro x v
  have hLower : (1 / (1 + theta) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      ConvexAnalysis.hessian (ConvexAnalysis.conjugate H) x :=
    (hessian_mem_Icc_of_regular le_rfl H theta hH hClose hTheta x).1
  have hPositive := ConvexAnalysis.isPositive_hessian_sub_smul_one_of_posSemidef
    (Matrix.le_iff.mp hLower)
  have hQuadratic := hPositive.inner_nonneg_left v
  simpa only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hessian_def,
    sub_nonneg] using hQuadratic

section

variable {n : ℕ} (H : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
variable (h_smooth : ContDiff ℝ ⊤ H)
variable (h_sub_smooth :
  ContDiff ℝ ⊤
    (H - (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ)))
variable (h_sub_compact :
  HasCompactSupport
    (H - (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ)))
variable (h_hessian_close : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ θ)
variable (h_theta : θ < 1)
variable (h_gradient_zero : gradient H 0 = 0)
variable (h_hessian_zero : ConvexAnalysis.hessian H 0 = 1)

include h_smooth h_sub_smooth h_sub_compact h_hessian_close h_theta
  h_gradient_zero h_hessian_zero

/-- The gradient of an analytic compactly supported perturbation of the standard
quadratic is a global smooth diffeomorphism when its Hessian stays uniformly within
distance less than one of the identity. -/
theorem gradient_diffeomorph :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x, e x = gradient H x := by
  -- The bound at the origin first shows that the approximation radius is nonnegative.
  have h_theta_nonneg : 0 ≤ θ :=
    (norm_nonneg (ConvexAnalysis.hessian H 0 - 1)).trans (h_hessian_close 0)
  let c : ℝ≥0 := ⟨θ, h_theta_nonneg⟩
  -- Apply the global smooth inverse theorem to the gradient's contraction remainder.
  have h_close_c : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ (c : ℝ) := by
    intro z
    change ‖ConvexAnalysis.hessian H z - 1‖ ≤ θ
    exact h_hessian_close z
  have h_approx := gradient_approximates_identity le_top H h_smooth c h_close_c
  have hc : (c : ℝ) < 1 := by
    change θ < 1
    exact h_theta
  obtain ⟨e, he, _⟩ := ApproximatesLinearOn.exists_diffeomorph_of_identity
    le_top (gradient H) c
    (contDiff_gradient le_top H h_smooth) h_approx hc
  exact ⟨e, he⟩

/-- The convex conjugate of an analytic compactly supported perturbation of the standard
quadratic is analytic when its Hessian stays uniformly within distance less than one of
the identity. -/
theorem contDiff_conjugate : ContDiff ℝ ⊤ (ConvexAnalysis.conjugate H) :=
  contDiff_conjugate_of_regular le_top H θ h_smooth h_hessian_close h_theta

/-- For an analytic quadratic-tail potential with Hessian uniformly within distance less
than one of the identity, the conjugate gradient equals the functional inverse of
the original gradient. -/
theorem gradient_conjugate :
    gradient (ConvexAnalysis.conjugate H) = Function.invFun (gradient H) :=
  gradient_conjugate_of_regular le_top H θ h_smooth h_hessian_close h_theta

/-- The Hessian of the convex conjugate is the inverse Hessian evaluated at the
inverse-gradient point. -/
theorem hessian_conjugate (x : EuclideanSpace ℝ (Fin n)) :
    ConvexAnalysis.hessian (ConvexAnalysis.conjugate H) x =
      (ConvexAnalysis.hessian H (Function.invFun (gradient H) x))⁻¹ :=
  hessian_conjugate_of_regular le_top H θ h_smooth h_hessian_close h_theta x

/-- The Hessian of the convex conjugate lies between the reciprocal scalar Hessian
bounds in the Loewner order. -/
theorem hessian_mem_Icc (x : EuclideanSpace ℝ (Fin n)) :
    ConvexAnalysis.hessian (ConvexAnalysis.conjugate H) x ∈
      Set.Icc ((1 / (1 + θ) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((1 / (1 - θ) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  hessian_mem_Icc_of_regular le_top H θ h_smooth h_hessian_close h_theta x

/-- The Hessian of the convex conjugate is pointwise within `θ / (1 - θ)` of the
identity in the Euclidean operator norm. -/
theorem norm_hessian_sub_one_le (x : EuclideanSpace ℝ (Fin n)) :
    ‖ConvexAnalysis.hessian (ConvexAnalysis.conjugate H) x - 1‖ ≤ θ / (1 - θ) :=
  norm_hessian_sub_one_le_of_regular le_top H θ h_smooth h_hessian_close h_theta x

/-- The conjugate of an analytic quadratic-tail potential with Hessian uniformly within
distance less than one of the identity remains analytic after subtracting the standard
quadratic. -/
theorem contDiff_conjugate_sub_standardQuadratic :
    ContDiff ℝ ⊤
      (ConvexAnalysis.conjugate H -
        (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ)) :=
  contDiff_conjugate_sub_standardQuadratic_of_regular le_top H θ h_smooth h_hessian_close h_theta

/-- The topological support of the convex conjugate's quadratic tail is contained in
the topological support of the original quadratic tail. -/
theorem tsupport_conjugate_sub_standardQuadratic_subset :
    tsupport
        (ConvexAnalysis.conjugate H -
          (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ)) ⊆
      tsupport (H - (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ)) :=
  tsupport_conjugate_sub_standardQuadratic_subset_of_regular le_top H θ h_smooth h_hessian_close h_theta

/-- Subtracting the standard quadratic from the convex conjugate gives a compactly
supported function. -/
theorem hasCompactSupport_conjugate_sub_standardQuadratic :
    HasCompactSupport
      (ConvexAnalysis.conjugate H -
        (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ)) := by
  -- The new closed support is a closed subset of the original compact support.
  exact IsCompact.of_isClosed_subset h_sub_compact isClosed_closure
    (tsupport_conjugate_sub_standardQuadratic_subset H θ h_smooth h_sub_smooth h_sub_compact
      h_hessian_close h_theta h_gradient_zero h_hessian_zero)

/-- The origin minimizes the conjugate of an analytic quadratic-tail potential whose
gradient vanishes there and whose Hessian stays uniformly within distance less than one
of the identity. -/
theorem isMinOn_conjugate_zero :
    IsMinOn (ConvexAnalysis.conjugate H) Set.univ 0 :=
  isMinOn_conjugate_zero_of_regular le_top H θ h_smooth h_hessian_close h_theta h_gradient_zero

/-- Every global minimizer of the conjugate of an analytic quadratic-tail potential is the
origin when the original gradient vanishes there and the original Hessian stays uniformly
within distance less than one of the identity. -/
theorem eq_zero_of_isMinOn_conjugate (x : EuclideanSpace ℝ (Fin n))
    (hx : IsMinOn (ConvexAnalysis.conjugate H) Set.univ x) : x = 0 := by
  have h_origin_min := isMinOn_conjugate_zero H θ h_smooth h_sub_smooth h_sub_compact
    h_hessian_close h_theta h_gradient_zero h_hessian_zero
  have h_value_eq : ConvexAnalysis.conjugate H x = ConvexAnalysis.conjugate H 0 :=
    le_antisymm (isMinOn_univ_iff.mp hx 0) (isMinOn_univ_iff.mp h_origin_min x)
  have hθ_nonneg : 0 ≤ θ :=
    (norm_nonneg (ConvexAnalysis.hessian H 0 - 1)).trans (h_hessian_close 0)
  let c : ℝ≥0 := ⟨θ, hθ_nonneg⟩
  have h_close_c : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ (c : ℝ) := by
    intro z
    exact h_hessian_close z
  have h_approx := gradient_approximates_identity le_top H h_smooth c h_close_c
  have hc : (c : ℝ) < 1 := h_theta
  have h_bij := (gradient_inverse_regular le_top H θ h_smooth h_hessian_close h_theta).1
  have h_diff := h_smooth.differentiable (by simp)
  have h_unique := (isGreatest_pairing_sub_at_inv_gradient H c h_diff h_approx hc h_bij x).2
  have h_inverse_zero := inv_gradient_zero le_top H θ h_smooth h_hessian_close h_theta h_gradient_zero
  have h_competitor_eq :
      ⟪x, (0 : EuclideanSpace ℝ (Fin n))⟫_ℝ - H 0 =
        ⟪x, Function.invFun (gradient H) x⟫_ℝ -
          H (Function.invFun (gradient H) x) := by
    calc
      ⟪x, (0 : EuclideanSpace ℝ (Fin n))⟫_ℝ - H 0 = -H 0 := by simp
      _ = ConvexAnalysis.conjugate H 0 := by
        rw [ConvexAnalysis.conjugate_eq_inner_inv_gradient H c h_diff h_approx hc h_bij 0,
          h_inverse_zero]
        simp
      _ = ConvexAnalysis.conjugate H x := h_value_eq.symm
      _ = ⟪x, Function.invFun (gradient H) x⟫_ℝ -
          H (Function.invFun (gradient H) x) :=
        ConvexAnalysis.conjugate_eq_inner_inv_gradient H c h_diff h_approx hc h_bij x
  have h_inverse_x : Function.invFun (gradient H) x = 0 :=
    (h_unique 0 h_competitor_eq).symm
  -- Apply the original gradient to the equality of inverse-gradient points.
  calc
    x = gradient H (Function.invFun (gradient H) x) :=
      (Function.rightInverse_invFun h_bij.2 x).symm
    _ = gradient H 0 := congrArg (gradient H) h_inverse_x
    _ = 0 := h_gradient_zero

/-- For an analytic quadratic-tail potential with Hessian uniformly within distance less
than one of the identity, the conjugate Hessian at zero is the identity if the original
gradient vanishes and the original Hessian is the identity there. -/
theorem hessian_conjugate_zero :
    ConvexAnalysis.hessian (ConvexAnalysis.conjugate H) 0 = 1 := by
  have h_inverse_zero := inv_gradient_zero le_top H θ h_smooth h_hessian_close h_theta h_gradient_zero
  -- Evaluate the inverse-Hessian formula at the fixed inverse-gradient point.
  rw [hessian_conjugate H θ h_smooth h_sub_smooth h_sub_compact h_hessian_close h_theta
    h_gradient_zero h_hessian_zero 0, h_inverse_zero, h_hessian_zero]
  exact inv_one

end

/-- The smooth convex-conjugacy data associated with a uniformly small Hessian
perturbation of the standard quadratic. -/
structure SmoothConjugateData {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (theta : ℝ) : Prop where
  gradientBijective : Function.Bijective (gradient H)
  conjugateSmooth : ContDiff ℝ ∞ (ConvexAnalysis.conjugate H)
  conjugateTailSmooth : ContDiff ℝ ∞
    (ConvexAnalysis.conjugate H -
      (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ))
  gradientConjugate :
    gradient (ConvexAnalysis.conjugate H) = Function.invFun (gradient H)
  hessianConjugate : ∀ x,
    ConvexAnalysis.hessian (ConvexAnalysis.conjugate H) x =
      (ConvexAnalysis.hessian H (Function.invFun (gradient H) x))⁻¹
  hessianBounds : ∀ x,
    ConvexAnalysis.hessian (ConvexAnalysis.conjugate H) x ∈
      Set.Icc ((1 / (1 + theta) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((1 / (1 - theta) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  hessianNorm : ∀ x,
    ‖ConvexAnalysis.hessian (ConvexAnalysis.conjugate H) x - 1‖ ≤
      theta / (1 - theta)
  supportSubset :
    tsupport
        (ConvexAnalysis.conjugate H -
          (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ)) ⊆
      tsupport (H - (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ))
  compactTail : HasCompactSupport
    (ConvexAnalysis.conjugate H -
      (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ))
  strongConvex : StrongConvexOn Set.univ (1 / (1 + theta))
    (ConvexAnalysis.conjugate H)
  uniqueMinimizer : ∀ x, IsMinOn (ConvexAnalysis.conjugate H) Set.univ x ↔ x = 0
  hessianZero : ConvexAnalysis.hessian (ConvexAnalysis.conjugate H) 0 = 1

/-- A C∞ compactly supported perturbation of the standard quadratic, with Hessian
uniformly within distance theta < 1 of the identity and gradient and Hessian
normalized at zero, satisfies the inverse-gradient, Hessian, support, strong
convexity and minimizer laws of SmoothConjugateData. -/
def smoothConjugateData {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (theta : ℝ)
    (hH : ContDiff ℝ ∞ H)
    (hTailSmooth : ContDiff ℝ ∞
      (H - (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ)))
    (hTailCompact : HasCompactSupport
      (H - (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ)))
    (hClose : ∀ z, ‖ConvexAnalysis.hessian H z - 1‖ ≤ theta)
    (hTheta : theta < 1) (hGradientZero : gradient H 0 = 0)
    (hHessianZero : ConvexAnalysis.hessian H 0 = 1) :
    SmoothConjugateData H theta := by
  -- Establish the inverse-gradient and Hessian interfaces once, then package them.
  have hInverseData := gradient_inverse_regular le_rfl H theta hH hClose hTheta
  have hConjugateSmooth := contDiff_conjugate_of_regular le_rfl H theta hH hClose hTheta
  have hGradientConjugate := gradient_conjugate_of_regular le_rfl H theta hH hClose hTheta
  have hHessianConjugate := hessian_conjugate_of_regular le_rfl H theta hH hClose hTheta
  have hBounds := hessian_mem_Icc_of_regular le_rfl H theta hH hClose hTheta
  have hNorm := norm_hessian_sub_one_le_of_regular le_rfl H theta hH hClose hTheta
  have hSupport := tsupport_conjugate_sub_standardQuadratic_subset_of_regular le_rfl H theta hH hClose hTheta
  have hCompact : HasCompactSupport
      (ConvexAnalysis.conjugate H -
        (standardQuadratic : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    IsCompact.of_isClosed_subset hTailCompact isClosed_closure hSupport
  have hStrong := strongConvexOn_conjugate H theta hH hClose hTheta
  have hOriginMin := isMinOn_conjugate_zero_of_regular le_rfl H theta hH hClose hTheta hGradientZero
  have hThetaNonneg : 0 ≤ theta :=
    (norm_nonneg (ConvexAnalysis.hessian H 0 - 1)).trans (hClose 0)
  have hm : 0 < 1 / (1 + theta) := by positivity
  have hUnique (x : EuclideanSpace ℝ (Fin n)) :
      IsMinOn (ConvexAnalysis.conjugate H) Set.univ x ↔ x = 0 := by
    constructor
    · intro hx
      exact (hStrong.strictConvexOn hm).eq_of_isMinOn hx hOriginMin
        (Set.mem_univ x) (Set.mem_univ 0)
    · intro hx
      rw [hx]
      exact hOriginMin
  have hInverseZero := inv_gradient_zero le_rfl H theta hH hClose hTheta hGradientZero
  have hHessianAtZero : ConvexAnalysis.hessian (ConvexAnalysis.conjugate H) 0 = 1 := by
    rw [hHessianConjugate 0, hInverseZero, hHessianZero]
    exact inv_one
  exact
    { gradientBijective := hInverseData.1
      conjugateSmooth := hConjugateSmooth
      conjugateTailSmooth := contDiff_conjugate_sub_standardQuadratic_of_regular le_rfl H theta hH hClose hTheta
      gradientConjugate := hGradientConjugate
      hessianConjugate := hHessianConjugate
      hessianBounds := hBounds
      hessianNorm := hNorm
      supportSubset := hSupport
      compactTail := hCompact
      strongConvex := hStrong
      uniqueMinimizer := hUnique
      hessianZero := hHessianAtZero }

end ConvexAnalysis.QuadraticTail
