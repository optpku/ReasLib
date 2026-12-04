/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import ReasLib.Analysis.Calculus.Gradient.OrthogonalSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

/-!
# Hessian bounds for orthogonal-sum objectives
-/

noncomputable section

universe u v

namespace EuclideanSpace.OrthogonalSum.Gradient

/-- Adding a half squared norm on an orthogonal summand preserves twice continuous
differentiability. -/
theorem contDiff_objective {iota : Type u} {kappa : Type v}
    [Fintype iota] [Fintype kappa] {f : EuclideanSpace ℝ iota → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (objective (κ := kappa) f) := by
  have hleft := hf.comp (left (ι := iota) (κ := kappa)).contDiff
  have hright : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (iota ⊕ kappa) =>
      ‖right p‖ ^ 2 / 2) :=
    ((right (ι := iota) (κ := kappa)).contDiff.norm_sq ℝ).div_const 2
  have hobjective := hleft.add hright
  have hobjectiveEq : objective (κ := kappa) f =
      fun p : EuclideanSpace ℝ (iota ⊕ kappa) =>
        (f ∘ left) p + ‖right p‖ ^ 2 / 2 := by
    funext p
    exact objective_apply f p
  rw [hobjectiveEq]
  exact hobjective

/-- If the original Hessian lies between `m I` and `M I`, adjoining an identity quadratic
block preserves those bounds whenever `m ≤ 1 ≤ M`. -/
theorem hasHessianBounds_objective {iota : Type u} {kappa : Type v}
    [Fintype iota] [Fintype kappa] {m M : ℝ} {f : EuclideanSpace ℝ iota → ℝ}
    (hf : ContDiff ℝ 2 f) (h : HasHessianBounds m M f) (hm : m ≤ 1) (hM : 1 ≤ M) :
    HasHessianBounds m M (objective (κ := kappa) f) := by
  have hfDiff : Differentiable ℝ f := by
    apply hf.differentiable
    norm_num
  have hgradientContDiff : ContDiff ℝ 1 (gradient f) := by
    have hfderivContDiff : ContDiff ℝ 1 (fderiv ℝ f) := by
      apply hf.fderiv_right
      norm_num
    unfold gradient
    exact hfderivContDiff.continuousLinearMap_comp
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ iota)).symm :
        StrongDual ℝ (EuclideanSpace ℝ iota) →L[ℝ] EuclideanSpace ℝ iota)
  have hgradientDiff : Differentiable ℝ (gradient f) := by
    apply hgradientContDiff.differentiable
    norm_num
  have hgradientEq : gradient (objective (κ := kappa) f) =
      fun p : EuclideanSpace ℝ (iota ⊕ kappa) =>
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm
          (gradient f (left p), right p) := by
    funext p
    exact gradient_objective (hfDiff (left p))
  apply HasHessianBounds.of_forall
  intro p
  have hgradLeft :
      HasFDerivAt (fun q : EuclideanSpace ℝ (iota ⊕ kappa) => gradient f (left q))
        ((hessian f (left p)).comp left) p := by
    have hgradF : HasFDerivAt (gradient f) (hessian f (left p)) (left p) := by
      rw [hessian_def]
      exact (hgradientDiff (left p)).hasFDerivAt
    exact hgradF.comp p (left (ι := iota) (κ := kappa)).hasFDerivAt
  have hpair := hgradLeft.prodMk (right (ι := iota) (κ := kappa)).hasFDerivAt
  have hblock :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := iota) (κ := kappa)).symm.hasFDerivAt.comp
      p hpair
  have hhessianAction (w : EuclideanSpace ℝ (iota ⊕ kappa)) :
      hessian (objective (κ := kappa) f) p w =
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm
          (hessian f (left p) (left w), right w) := by
    have hblockFDeriv := hblock.fderiv
    simp only [Function.comp_def] at hblockFDeriv
    rw [hessian_def, hgradientEq, hblockFDeriv]
    rfl
  apply HasHessianBoundsAt.of_quadraticForm
  · exact hessian_isSelfAdjoint ((contDiff_objective hf).contDiffAt)
  · intro w
    have hbounds := (h.at (left p)).quadraticForm (left w)
    have hrightNonneg : 0 ≤ ‖right w‖ ^ 2 := sq_nonneg _
    have hlowerRight : m * ‖right w‖ ^ 2 ≤ 1 * ‖right w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hm hrightNonneg
    have hupperRight : 1 * ‖right w‖ ^ 2 ≤ M * ‖right w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hM hrightNonneg
    have hquadratic :
        inner ℝ (hessian (objective (κ := kappa) f) p w) w =
          inner ℝ (hessian f (left p) (left w)) (left w) + ‖right w‖ ^ 2 := by
      rw [hhessianAction, inner_eq_left_add_right]
      simp only [left_sumEquivProd_symm, right_sumEquivProd_symm,
        real_inner_self_eq_norm_sq]
    rw [hquadratic, norm_sq_eq_left_add_right]
    constructor
    · nlinarith [hbounds.1]
    · nlinarith [hbounds.2]

/-- For a twice continuously differentiable objective, adjoining an identity quadratic
block gives a Hessian acting by the original Hessian on the left coordinates and by
the identity on the right coordinates. -/
theorem hessian_objective_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (p w : EuclideanSpace ℝ (ι ⊕ κ)) :
    hessian (objective (κ := κ) f) p w =
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm
        (hessian f (left p) (left w), right w) := by
  have hdiff : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hgradDiff : Differentiable ℝ (gradient f) :=
    (hf.gradient_succ (n := 1)).differentiable_one
  have hgradEq : gradient (objective (κ := κ) f) =
      fun q ↦ (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm
        (gradient f (left q), right q) := by
    funext q
    exact gradient_objective (hdiff _)
  have hleft : HasFDerivAt (fun q : EuclideanSpace ℝ (ι ⊕ κ) ↦ gradient f (left q))
      ((hessian f (left p)).comp left) p := by
    have hgradF : HasFDerivAt (gradient f) (hessian f (left p)) (left p) := by
      rw [hessian_def]
      exact (hgradDiff (left p)).hasFDerivAt
    exact hgradF.comp p (left (ι := ι) (κ := κ)).hasFDerivAt
  have hpair := hleft.prodMk (right (ι := ι) (κ := κ)).hasFDerivAt
  have hblock := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).symm.hasFDerivAt.comp
    p hpair
  have hderiv := hblock.fderiv
  simp only [Function.comp_def] at hderiv
  rw [hessian_def, hgradEq, hderiv]
  rfl

/-- For a twice continuously differentiable objective, the difference of the Hessians
after adjoining an identity quadratic block is supported on the original coordinates,
so its operator norm is bounded by the original Hessian difference norm. -/
theorem norm_hessian_objective_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (p q : EuclideanSpace ℝ (ι ⊕ κ)) :
    ‖hessian (objective (κ := κ) f) p - hessian (objective (κ := κ) f) q‖ ≤
      ‖hessian f (left p) - hessian f (left q)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  have hnorm :
      ‖(hessian (objective (κ := κ) f) p - hessian (objective (κ := κ) f) q) w‖ =
        ‖(hessian f (left p) - hessian f (left q)) (left w)‖ := by
    have hsquare := norm_sq_eq_left_add_right
      ((hessian (objective (κ := κ) f) p - hessian (objective (κ := κ) f) q) w)
    simp only [sub_apply, hessian_objective_apply hf, map_sub,
      left_sumEquivProd_symm, right_sumEquivProd_symm, sub_self,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsquare
    simpa only [sub_apply, hessian_objective_apply hf] using
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsquare
  rw [hnorm]
  exact ((hessian f (left p) - hessian f (left q)).le_opNorm (left w)).trans
    (mul_le_mul_of_nonneg_left (norm_left_le w) (norm_nonneg _))

/-- For a twice continuously differentiable objective, restriction to the original
coordinates bounds its Hessian difference norm by that of the identity quadratic
extension at the left-embedded points. -/
theorem norm_hessian_sub_le_objective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (x y : EuclideanSpace ℝ ι) :
    ‖hessian f x - hessian f y‖ ≤
      ‖hessian (objective (κ := κ) f) (EuclideanSpace.OrthogonalSum.inl x) -
        hessian (objective (κ := κ) f) (EuclideanSpace.OrthogonalSum.inl y)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  let A := hessian (objective (κ := κ) f) (EuclideanSpace.OrthogonalSum.inl x) -
    hessian (objective (κ := κ) f) (EuclideanSpace.OrthogonalSum.inl y)
  have hproj : left (A (EuclideanSpace.OrthogonalSum.inl w)) =
      (hessian f x - hessian f y) w := by
    simp only [A, sub_apply, hessian_objective_apply hf, map_sub,
      left_sumEquivProd_symm, left_inl]
  rw [← hproj]
  apply (norm_left_le _).trans
  simpa only [EuclideanSpace.OrthogonalSum.norm_inl] using
    A.le_opNorm (EuclideanSpace.OrthogonalSum.inl w)

/-- For a twice continuously differentiable objective, adjoining an identity quadratic
block preserves a global Hölder Hessian bound with the same nonnegative constant `C`
and nonnegative exponent `β`. -/
theorem hessianHolder_objective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (h : ∀ x y, ‖hessian f x - hessian f y‖ ≤ C * ‖x - y‖ ^ β)
    (p q : EuclideanSpace ℝ (ι ⊕ κ)) :
    ‖hessian (objective (κ := κ) f) p - hessian (objective (κ := κ) f) q‖ ≤
      C * ‖p - q‖ ^ β := by
  apply (norm_hessian_objective_sub_le hf p q).trans
  apply (h (left p) (left q)).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.rpow_le_rpow (norm_nonneg _) _ hβ
  rw [← map_sub]
  exact norm_left_le (p - q)

end EuclideanSpace.OrthogonalSum.Gradient
