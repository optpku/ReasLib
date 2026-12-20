/-
Source: https://github.com/lsernau/grh-lean
GRH compact, Copyright 2026 Anthropic, PBC. See LICENSES/GRH/NOTICE.
-/

import ReasLib.MeasureTheory.Measure.Haar.Complex
import ReasLib.Analysis.SpecialFunctions.Gaussian.Mellin
import ReasLib.LinearAlgebra.Matrix.ClassicalInstances

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

/-! # Hua’s determinant integral
We bound the integral one row at a time using the Mellin integral for a Gaussian volume.
-/

noncomputable section

open Matrix Complex MeasureTheory Real GaussianFourier Finset Fintype
open CStarAlgebra ComplexConjugate ComplexOrder MatrixOrder Norms.L2Operator Function

/-- Hua's integral bound: for M positive definite and S invertible of size k, c ≥ 0, r ≥ k, y_i
= x_iS + a_i, the integral of c|det(M + Σ_{i∈s} y_iᴴy_i)|^{−(|s|+r)} over rows x_i ∈ ℂ^k, i
∈ s, is at most c(π^k/(k!|det S|²))^{|s|}|det M|^{−r}.

Known result: an upper bound for Hua's determinant integral. -/
lemma hua_integral_le {ι κ : Type} [Fintype κ] {M : Matrix κ κ ℂ} S (hS : det S ≠ 0) (a :
  ι → _) (hM : M.PosDef) {c} (hc : 0 ≤ c) s {r} (hr : Fintype.card κ ≤ r) x :
  (∫⋯∫⁻_s, fun x ↦ .ofReal (c * ‖(M + ∑ i ∈ s,
  vecMulVec (star (x i ᵥ* S + a i)) (x i ᵥ* S + a i)).det‖⁻¹ ^ (s.card + r))) x ≤ .ofReal (c *
  ((π ^ Fintype.card κ / (Fintype.card κ).factorial / ‖S.det‖ ^ 2) ^ s.card * ‖M.det‖⁻¹ ^ r)) := by
  induction' s using Finset.induction with i s hi ih generalizing M r x; simp
  grw [lmarginal_insert _ (by fun_prop) hi, lintegral_mono fun v ↦ (ih (hM.add_posSemidef
    (posSemidef_vecMulVec_star_self (v ᵥ* S + a i))) hr.step (update x i v)).trans' (by
    grind [updateFinset, lmarginal])]
  obtain ⟨C, _, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hM.isStrictlyPositive
  have := by
    exact_mod_cast (IsGaussianVolume.complexSq.pi (ι := κ)).lintegral_inv_add_rpow
      one_pos (lt_add_one _)
      (hq := by fun_prop)
  simp_all [Real.Gamma_nat_eq_factorial, isUnit_iff_isUnit_det, star_eq_conjTranspose]
  grw [pow_succ' (_ / _), mul_assoc, div_mul_comm, ENNReal.ofReal_mul, ← this, add_le_add_left hr,
    ← lintegral_add_right_eq_self _ (-a i ᵥ* S⁻¹), MeasureTheory.Measure.lintegral_eq_det_mul_comp_mulVec volume (C * S⁻¹)ᵀ]
  simp (disch := finiteness) only [← lintegral_const_mul', ← ENNReal.ofReal_mul]; congr! 3
  any_goals simp [vecMulVec_eq Unit, mul_apply, RCLike.mul_conj, mul_pow, ↓mulVec_transpose, *,
    ← conjTranspose_replicateRow, replicateRow_vecMul, Matrix.mul_assoc, det_add_mul, add_vecMul]
  rw_mod_cast [norm_of_nonneg]; field; repeat finiteness
