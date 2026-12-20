/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic
public import ReasLib.Analysis.Calculus.LSmooth
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.EReal
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Smooth
public import ReasLib.Analysis.KurdykaLojasiewicz.Basic

/-!
# The Kurdyka–Łojasiewicz inequality for the half squared norm

On a real inner-product space, the Fréchet derivative of the half squared
norm is the inner-product dual map and is Lipschitz with constant one.
For the corresponding extended-real objective, the strong limiting
subdifferential is a singleton and its distance from zero is the norm of
the point. This gives the Kurdyka–Łojasiewicz inequality at zero with
desingularizer `t ↦ 2 * Real.sqrt t` on the positive energy band below one.
The results apply in incomplete and infinite-dimensional spaces.
-/

@[expose] public section

section
noncomputable section
open Set Filter Topology InnerProductSpace

section QuadraticModel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private theorem half_norm_sq_hasFDerivAt (x : E) :
    HasFDerivAt (fun y : E => ‖y‖^2/2) (toDualMap ℝ E x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (1/2:ℝ)
  convert! h using 1
  · funext y
    change ‖y‖^2/2 = (1/2:ℝ)*‖y‖^2
    ring
  · ext y
    simp only [two_smul,smul_apply,add_apply,toDualMap_apply_apply]
    change inner ℝ x y = (1/2:ℝ)*(inner ℝ x y+inner ℝ x y)
    ring

/- The half squared norm has Lipschitz derivative constant one, even when the
inner-product space is incomplete. -/
theorem is_l_smooth_on_half_norm_sq :
    is_l_smooth_on (fun x : E => ‖x‖^2/2) univ 1 := by
  rw [is_l_smooth_on_iff]
  refine ⟨fun x _ => (half_norm_sq_hasFDerivAt x).differentiableAt,?_⟩
  intro x _ y _
  rw [(half_norm_sq_hasFDerivAt x).fderiv,(half_norm_sq_hasFDerivAt y).fderiv]
  simpa only [←map_sub,(toDualMap ℝ E).norm_map,NNReal.coe_one,one_mul] using le_refl ‖x-y‖

/- A quadratic EReal objective satisfies KL at zero with the norm-dual limiting
slope and a square-root desingularizer. No completeness or finite dimension is
needed; the inequality controls the positive energy band. -/
theorem hasKLAtEReal_half_norm_sq :
    HasKLAtEReal (fun x : E => ((‖x‖^2/2:ℝ):EReal))
      (fun x => Metric.infEDist (0 : StrongDual ℝ E)
        (strongLimitingSubdifferential (fun y : E => ((‖y‖^2/2:ℝ):EReal)) x)) (0:E) := by
  have hsingleton (x : E) : strongLimitingSubdifferential
      (fun y : E => ((‖y‖^2/2:ℝ):EReal)) x = {toDualMap ℝ E x} := by
    rw [strongLimitingSubdifferential_coe]
    exact strongLimitingSubdifferentialAt_eq_singleton_of_hasFDerivAt
      (Eventually.of_forall half_norm_sq_hasFDerivAt) (toDualMap ℝ E).continuous.continuousAt
  refine ⟨0,by simp,1,by norm_num,univ,univ_mem,fun t => 2*Real.sqrt t,?_,?_⟩
  · simpa only [Real.sqrt_eq_rpow] using
      IsKLDesingularizer.rpow (a := 2) (q := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num) 1
  · intro y _ b hb hband
    have hb' : b = ‖y‖^2/2 := (EReal.coe_injective hb).symm
    subst b
    have he : 0 < ‖y‖^2/2 := hband.1
    have hs : 0 < Real.sqrt (‖y‖^2/2) := Real.sqrt_pos.mpr he
    have hle : Real.sqrt (‖y‖^2/2) ≤ ‖y‖ := by
      calc
        Real.sqrt (‖y‖^2/2) ≤ Real.sqrt (‖y‖^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])
        _ = ‖y‖ := Real.sqrt_sq (norm_nonneg _)
    have hd : deriv (fun t : ℝ => 2*Real.sqrt t) (‖y‖^2/2) = 1/Real.sqrt (‖y‖^2/2) := by
      rw [((Real.hasDerivAt_sqrt he.ne').const_mul 2).deriv]
      field_simp
    have hrelative : 1 ≤ (1/Real.sqrt (‖y‖^2/2))*‖y‖ := by
      rw [one_div,mul_comm,←div_eq_mul_inv]
      exact (one_le_div hs).mpr hle
    dsimp only
    rw [sub_zero,hd,hsingleton,Metric.infEDist_singleton,edist_dist,dist_zero_left,
      (toDualMap ℝ E).norm_map,←ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.one_le_ofReal.mpr hrelative
end QuadraticModel
