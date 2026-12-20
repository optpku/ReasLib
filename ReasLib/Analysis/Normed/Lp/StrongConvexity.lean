/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.QuadraticSmooth
public import ReasLib.Analysis.Normed.Lp.Dual
import ReasLib.Analysis.Normed.Convex

/-!
# Squared ℓᵖ norms and strong convexity

Under the coordinate dot product, the Fenchel conjugate of half the squared
finite ℓᑫ norm is half the squared ℓᵖ norm for Hölder-conjugate exponents
`p` and `q`. If the half squared ℓᑫ norm is globally `1 / σ)-smooth, the
half squared ℓᵖ norm is globally `σ`-strongly convex for `σ > 0`.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 5.
-/

public section

noncomputable section

namespace WithLp

/-- For Hölder-conjugate exponents `p` and `q`, the Fenchel conjugate of half the squared
`ℓ_q` norm at the coordinate pairing with `x` is half the squared `ℓ_p` norm of `x`. -/
theorem conjugate_half_norm_sq_apply_lpPairingDual
    {n : ℕ} {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hpq : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q))
    (x : WithLp (ENNReal.ofReal p) (Fin n → ℝ)) :
    conjugate_function
      (Function.toEReal (fun z : WithLp (ENNReal.ofReal q) (Fin n → ℝ) ↦ ‖z‖ ^ (2 : ℕ) / 2))
      (lpPairingDual (ENNReal.ofReal q) (WithLp.ofLp x)) =
        ((‖x‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) := by
  have hdual : dualNorm (lpPairingDual (ENNReal.ofReal q) (WithLp.ofLp x)) = ‖x‖ := by
    simpa only [WithLp.toLp_ofLp] using
      dualNorm_lpPairingDual_eq_conjugate_lp_norm hpq.symm (WithLp.ofLp x)
  change conjugate_function
    (fun z : WithLp (ENNReal.ofReal q) (Fin n → ℝ) ↦ ((‖z‖ ^ (2 : ℕ) / 2 : ℝ) : EReal))
    (lpPairingDual (ENNReal.ofReal q) (WithLp.ofLp x)) = _
  simpa only [div_eq_mul_inv, one_mul, mul_comm, hdual] using
    half_squared_norm_conjugate_eq_half_dualNorm_sq
      (lpPairingDual (ENNReal.ofReal q) (WithLp.ofLp x))

/-- The coordinate dot product defines a linear map from the finite `ℓ_p` model
to the continuous dual of the finite `ℓ_q` model. -/
private def pairingStrongDualMap
    (n : ℕ) (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] :
    WithLp (ENNReal.ofReal p) (Fin n → ℝ) →ₗ[ℝ]
      StrongDual ℝ (WithLp (ENNReal.ofReal q) (Fin n → ℝ)) :=
  let G : Type := WithLp (ENNReal.ofReal q) (Fin n → ℝ)
  let A₀ : WithLp (ENNReal.ofReal p) (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ G :=
    { toFun := fun x ↦ lpPairingDual (ENNReal.ofReal q) (WithLp.ofLp x)
      map_add' := by
        intro x y
        ext z
        simp [lpPairingDual_apply, dotProduct, WithLp.ofLp_add, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro a x
        ext z
        simp [lpPairingDual_apply, dotProduct, WithLp.ofLp_smul, Finset.mul_sum,
          mul_assoc, mul_comm] }
  (LinearMap.toContinuousLinearMap : Module.Dual ℝ G ≃ₗ[ℝ] StrongDual ℝ G).toLinearMap.comp A₀

/-- For Hölder-conjugate exponents, the coordinate pairing map preserves the norm. -/
private theorem pairingStrongDualMap_norm
    (n : ℕ) {p q : ℝ} (hpqENN : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q))
    [Fact (1 ≤ ENNReal.ofReal q)] (x : WithLp (ENNReal.ofReal p) (Fin n → ℝ)) :
    ‖pairingStrongDualMap n p q x‖ = ‖x‖ := by
  calc
    ‖pairingStrongDualMap n p q x‖ =
        ‖LinearMap.toContinuousLinearMap (lpPairingDual (ENNReal.ofReal q) (WithLp.ofLp x))‖ := by
          rfl
    _ = dualNorm (lpPairingDual (ENNReal.ofReal q) (WithLp.ofLp x)) := by
          rw [← dualNorm_eq_toContinuousLinearMap_norm]
    _ = ‖x‖ := by
          simpa only [WithLp.toLp_ofLp] using
            dualNorm_lpPairingDual_eq_conjugate_lp_norm hpqENN.symm (WithLp.ofLp x)

/-- For Hölder-conjugate exponents `p` and `q` and `σ > 0`, global `(1 / σ)`-smoothness
of half the squared finite `ℓ_q` norm implies global `σ`-strong convexity of half the
squared finite `ℓ_p` norm. -/
theorem strongConvexOn_half_norm_sq_of_holderConjugate_smooth
    {n : ℕ} {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hpq : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q))
    {σ : ℝ} (hσ : 0 < σ)
    (hsmooth : is_l_smooth_on
      (fun z : WithLp (ENNReal.ofReal q) (Fin n → ℝ) ↦ ‖z‖ ^ (2 : ℕ) / 2)
      Set.univ (Real.toNNReal (1 / σ))) :
    StrongConvexOn Set.univ σ
      (fun x : WithLp (ENNReal.ofReal p) (Fin n → ℝ) ↦ ‖x‖ ^ (2 : ℕ) / 2) := by
  let G := WithLp (ENNReal.ofReal q) (Fin n → ℝ)
  let h : StrongDual ℝ G → ℝ := fun η ↦
    (conjugate_function_strongDual
      (Function.toEReal (fun z : G ↦ ‖z‖ ^ (2 : ℕ) / 2)) η).toReal
  let A := pairingStrongDualMap n p q
  have hstar : StrongConvexOn Set.univ σ h :=
    strongConvexOn_toReal_conjugate_half_norm_sq hσ hsmooth
  have hpull : StrongConvexOn Set.univ σ (fun x ↦ h (A x)) :=
    strongConvexOn_comp_of_normPreservingLinearMap A (pairingStrongDualMap_norm n hpq) hstar
  have heq : (fun x ↦ h (A x)) = (fun x ↦ ‖x‖ ^ (2 : ℕ) / 2) := by
    funext x
    change (conjugate_function
      (Function.toEReal (fun z : G ↦ ‖z‖ ^ (2 : ℕ) / 2))
      (lpPairingDual (ENNReal.ofReal q) (WithLp.ofLp x))).toReal = _
    rw [conjugate_half_norm_sq_apply_lpPairingDual hpq x, EReal.toReal_coe]
  rwa [heq] at hpull

end WithLp

end

end
