/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/README.md (formalization contributor).
-/

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Global smooth inversion of perturbations of the identity

On a real Banach space, a map that differs from the identity by a strict
contraction is a global homeomorphism. If the map is at least infinitely
continuously differentiable, it is a diffeomorphism and its inverse has the
same order of regularity. The contraction bound places every derivative
within operator norm one of the identity, so each derivative is invertible.
-/

public section

open scoped ContDiff Manifold NNReal

namespace ApproximatesLinearOn

/-- A continuous linear endomorphism less than one from the identity is a continuous
linear equivalence. -/
private lemma exists_continuousLinearEquiv_of_norm_sub_one_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (hA : ‖A - 1‖ < 1) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = A := by
  -- Rewrite `A` as a Neumann-series unit around the identity.
  have h_one_sub : ‖1 - A‖ < 1 := by
    calc
      ‖1 - A‖ = ‖-(1 - A)‖ := (norm_neg _).symm
      _ = ‖A - 1‖ := by rw [neg_sub]
      _ < 1 := hA
  have h_unit : IsUnit A := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h_one_sub
  -- The canonical equivalence associated to this unit has underlying map `A`.
  refine ⟨ContinuousLinearEquiv.ofUnit h_unit.unit, ?_⟩
  exact h_unit.unit_spec

/-- A global perturbation of the identity by a contraction on a real Banach space
is a smooth diffeomorphism if the map is at least C∞. Its inverse has the full
regularity order of the original map. -/
theorem exists_diffeomorph_of_identity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r : ℕ∞ω} (hr : ∞ ≤ r) (f : E → E) (c : ℝ≥0) (h_smooth_f : ContDiff ℝ r f)
    (h_approx : ApproximatesLinearOn f (1 : E →L[ℝ] E) Set.univ c)
    (hc : (c : ℝ) < 1) :
    ∃ e : E ≃ₘ[ℝ] E, (∀ x, e x = f x) ∧ ContDiff ℝ r (e.symm : E → E) := by
  classical
  have h_zero_lt_infty : (0 : ℕ∞ω) < ∞ := by simp
  have hr_ne_zero : r ≠ 0 := (h_zero_lt_infty.trans_le hr).ne'
  -- The approximation theorem first supplies a global homeomorphism.
  have h_threshold :
      Subsingleton E ∨
        c < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl]
    by_cases hnorm : ‖ContinuousLinearMap.id ℝ E‖₊ = 0
    · left
      have hid : ContinuousLinearMap.id ℝ E = 0 := nnnorm_eq_zero.mp hnorm
      have hzero (x : E) : x = 0 :=
        DFunLike.congr_fun hid x
      exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩
    · right
      have hnorm_pos : 0 < ‖ContinuousLinearMap.id ℝ E‖₊ := pos_iff_ne_zero.mpr hnorm
      have hnorm_le : ‖ContinuousLinearMap.id ℝ E‖₊ ≤ 1 := by
        exact_mod_cast ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
      have hc' : c < 1 := by exact_mod_cast hc
      exact hc'.trans_le ((one_le_inv₀ hnorm_pos).mpr hnorm_le)
  have h_approx_refl :
      ApproximatesLinearOn f
        (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) Set.univ c := by
    have h_refl : (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) = 1 := by
      ext x
      rfl
    rw [h_refl]
    exact h_approx
  let home : E ≃ₜ E := ApproximatesLinearOn.toHomeomorph f h_approx_refl h_threshold
  have h_home_apply (x : E) : home x = f x := by
    rfl
  have h_home_fun : (home : E → E) = f := funext h_home_apply
  have h_home_smooth : ContDiff ℝ r (home : E → E) := by
    rw [h_home_fun]
    exact h_smooth_f
  -- Differentiating the Lipschitz remainder shows every derivative is invertible.
  have h_remainder_lipschitz : LipschitzWith c (f - ⇑(1 : E →L[ℝ] E)) := by
    rw [← lipschitzOnWith_univ]
    exact h_approx.lipschitzOnWith
  have h_derivative_close (x : E) : ‖fderiv ℝ f x - 1‖ < 1 := by
    have h_f_diff : DifferentiableAt ℝ f x :=
      (h_smooth_f.differentiable hr_ne_zero).differentiableAt
    have h_id_diff : DifferentiableAt ℝ (1 : E →L[ℝ] E) x :=
      (1 : E →L[ℝ] E).differentiableAt
    have h_fderiv_sub :
        fderiv ℝ (f - ⇑(1 : E →L[ℝ] E)) x = fderiv ℝ f x - 1 := by
      simpa only [ContinuousLinearMap.fderiv] using fderiv_sub h_f_diff h_id_diff
    calc
      ‖fderiv ℝ f x - 1‖ = ‖fderiv ℝ (f - ⇑(1 : E →L[ℝ] E)) x‖ :=
        congrArg norm h_fderiv_sub.symm
      _ ≤ c := norm_fderiv_le_of_lipschitz ℝ h_remainder_lipschitz
      _ < 1 := hc
  have h_derivative_equiv (x : E) :
      ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = fderiv ℝ f x :=
    exists_continuousLinearEquiv_of_norm_sub_one_lt_one _ (h_derivative_close x)
  choose f' hf' using h_derivative_equiv
  have h_home_deriv (x : E) : HasFDerivAt home (f' x : E →L[ℝ] E) x := by
    rw [hf' x]
    rw [h_home_fun]
    exact (h_smooth_f.differentiable hr_ne_zero).differentiableAt.hasFDerivAt
  have h_inverse_smooth : ContDiff ℝ r (home.symm : E → E) :=
    home.contDiff_symm h_home_deriv h_home_smooth
  -- Package the homeomorphism and the two smoothness statements.
  let e : E ≃ₘ[ℝ] E :=
    { toEquiv := home.toEquiv
      contMDiff_toFun := (h_home_smooth.of_le hr).contMDiff
      contMDiff_invFun := (h_inverse_smooth.of_le hr).contMDiff }
  refine ⟨e, fun x ↦ h_home_apply x, ?_⟩
  exact h_inverse_smooth

end ApproximatesLinearOn
