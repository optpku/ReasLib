/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.Dual
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Dual norms on weighted ℓ² products

On a finite product of real normed spaces with positive weights, rescaling
each factor functional by the inverse square root of its weight realizes
the weighted pairing on the ordinary ℓ² product. Its dual norm is the
supremum of the absolute pairing on the weighted unit ball. For continuous
factor functionals, the squared dual norm is the sum of their squared dual
norms divided by the corresponding weights.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 1.
-/

open scoped BigOperators

@[expose] public section

noncomputable section

universe u

variable {ι : Type u} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, NormedSpace ℝ (E i)]

/-- The linear functional on the finite L² product obtained by inverse-square-root rescaling
of each factor functional. -/
abbrev compositeWeightedL2PiLpPairing
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) :
    Module.Dual ℝ (PiLp (2 : ENNReal) E) :=
  (piDualPairing (fun i ↦ (Real.sqrt (ω i : ℝ))⁻¹ • v i)).comp
    (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E).toLinearEquiv.toLinearMap

/-- Evaluation of `compositeWeightedL2PiLpPairing` is the inverse-square-root-weighted sum of the
factor pairings. -/
@[simp] theorem compositeWeightedL2PiLpPairing_apply
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) (x : PiLp (2 : ENNReal) E) :
    compositeWeightedL2PiLpPairing ω v x =
      ∑ i, (Real.sqrt (ω i : ℝ))⁻¹ * v i (x i) := by
  simp [compositeWeightedL2PiLpPairing, piDualPairing_apply]

/-- The supremum of the absolute coordinate pairing over the weighted closed unit ball equals
the dual norm of the inverse-square-root-rescaled functional on the finite L² product. -/
theorem PiLp.sSup_piDualPairing_weightedUnitBall_eq_dualNorm
    [FiniteDimensional ℝ (PiLp (2 : ENNReal) E)]
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) :
    sSup ((fun u : ∀ i, E i ↦ |piDualPairing v u|) ''
      {u | √(∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ)) ≤ 1}) =
      dualNorm (compositeWeightedL2PiLpPairing ω v) := by
  have hnorm (u : ∀ i, E i) :
      ‖WithLp.toLp (2 : ENNReal) (fun i ↦ Real.sqrt (ω i : ℝ) • u i)‖ =
        √(∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ)) := by
    rw [PiLp.norm_eq_of_L2]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (ω i).2.le]
  have hpair (u : ∀ i, E i) :
      compositeWeightedL2PiLpPairing ω v
          (WithLp.toLp (2 : ENNReal) (fun i ↦ Real.sqrt (ω i : ℝ) • u i)) =
        piDualPairing v u := by
    rw [compositeWeightedL2PiLpPairing_apply, piDualPairing_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : Real.sqrt (ω i : ℝ) ≠ 0 := (Real.sqrt_pos.2 (ω i).2).ne'
    simp [map_smul, hs]
  let S : Set ℝ :=
    (fun u : ∀ i, E i ↦ |piDualPairing v u|) ''
      {u | √(∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ)) ≤ 1}
  let T : Set ℝ :=
    (fun x : PiLp (2 : ENNReal) E ↦ |compositeWeightedL2PiLpPairing ω v x|) ''
      Metric.closedBall (0 : PiLp (2 : ENNReal) E) 1
  have hST : S = T := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨WithLp.toLp (2 : ENNReal) (fun i ↦ Real.sqrt (ω i : ℝ) • u i), ?_, ?_⟩
      · exact mem_closedBall_zero_iff.mpr <| by simpa only [hnorm] using! hu
      · exact congrArg abs (hpair u)
    · rintro ⟨x, hx, rfl⟩
      let u : ∀ i, E i := fun i ↦ (Real.sqrt (ω i : ℝ))⁻¹ • x i
      have hrescale :
          WithLp.toLp (2 : ENNReal) (fun i ↦ Real.sqrt (ω i : ℝ) • u i) = x := by
        ext i
        have hs : Real.sqrt (ω i : ℝ) ≠ 0 := (Real.sqrt_pos.2 (ω i).2).ne'
        simp [u, hs]
      refine ⟨u, ?_, ?_⟩
      · change √(∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ)) ≤ 1
        rw [← hnorm u, hrescale]
        exact mem_closedBall_zero_iff.mp hx
      · simpa only [hrescale] using congrArg abs (hpair u).symm
  calc
    sSup S = sSup T := by rw [hST]
    _ = ‖(compositeWeightedL2PiLpPairing ω v).toContinuousLinearMap‖ := by
      simpa [T, Real.norm_eq_abs] using
        ContinuousLinearMap.sSup_unitClosedBall_eq_norm
          ((compositeWeightedL2PiLpPairing ω v).toContinuousLinearMap)
    _ = dualNorm (compositeWeightedL2PiLpPairing ω v) := by
      rw [dualNorm_eq_toContinuousLinearMap_norm]

/-- A vector in the weighted L² closed unit ball realizes the inverse-weighted quadratic
dual-norm sum. -/
private lemma PiLp.exists_piDualPairing_weightedUnitBall_eq_weightedDualNormSum
    [∀ i, FiniteDimensional ℝ (E i)]
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) :
    let A := √(∑ i, (ω i : ℝ)⁻¹ * dualNorm (v i) ^ (2 : ℕ))
    ∃ u : ∀ i, E i, √(∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ)) ≤ 1 ∧ piDualPairing v u = A := by
  classical
  let A := √(∑ i, (ω i : ℝ)⁻¹ * dualNorm (v i) ^ (2 : ℕ))
  by_cases hA : A = 0
  · refine ⟨0, ?_, ?_⟩
    · simp
    · simp [A, hA, piDualPairing_apply]
  · choose x hxball hxdual using fun i ↦ exists_dualNorm_eq_apply (v i)
    let u : ∀ i, E i := fun i ↦ (((ω i : ℝ)⁻¹ * dualNorm (v i)) / A) • x i
    have hA_pos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA)
    have hcoeff_nonneg : ∀ i : ι, 0 ≤ ((ω i : ℝ)⁻¹ * dualNorm (v i)) / A := by
      intro i
      have hω_nonneg : 0 ≤ (ω i : ℝ)⁻¹ := inv_nonneg.mpr (ω i).2.le
      have hv_nonneg : 0 ≤ dualNorm (v i) := by
        rw [dualNorm_eq_toContinuousLinearMap_norm]
        exact norm_nonneg _
      exact div_nonneg (mul_nonneg hω_nonneg hv_nonneg) hA_pos.le
    have hu_norm_le : ∀ i : ι, ‖u i‖ ≤ ((ω i : ℝ)⁻¹ * dualNorm (v i)) / A := by
      intro i
      have hcoeff_abs :
          |((ω i : ℝ)⁻¹ * dualNorm (v i) / A)| =
            ((ω i : ℝ)⁻¹ * dualNorm (v i) / A) := abs_of_nonneg (hcoeff_nonneg i)
      calc
        ‖u i‖ = |((ω i : ℝ)⁻¹ * dualNorm (v i) / A)| * ‖x i‖ := by
          change ‖(((ω i : ℝ)⁻¹ * dualNorm (v i)) / A) • x i‖ =
              |((ω i : ℝ)⁻¹ * dualNorm (v i) / A)| * ‖x i‖
          rw [norm_smul, Real.norm_eq_abs]
        _ = (((ω i : ℝ)⁻¹ * dualNorm (v i)) / A) * ‖x i‖ := by rw [hcoeff_abs]
        _ ≤ (((ω i : ℝ)⁻¹ * dualNorm (v i)) / A) * 1 := by
          exact mul_le_mul_of_nonneg_left (hxball i) (hcoeff_nonneg i)
        _ = ((ω i : ℝ)⁻¹ * dualNorm (v i)) / A := by ring
    have hsum_nonneg : 0 ≤ ∑ i, (ω i : ℝ)⁻¹ * dualNorm (v i) ^ (2 : ℕ) := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      exact mul_nonneg (inv_nonneg.mpr (ω i).2.le) (sq_nonneg _)
    have hsum_eq :
        ∑ i, (ω i : ℝ)⁻¹ * dualNorm (v i) ^ (2 : ℕ) = A ^ (2 : ℕ) := by
      dsimp [A]
      symm
      exact Real.sq_sqrt hsum_nonneg
    have hu_sq_le_one : ∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ) ≤ 1 := by
      calc
        ∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ) ≤
            ∑ i, (ω i : ℝ) *
              ((((ω i : ℝ)⁻¹ * dualNorm (v i)) / A) ^ (2 : ℕ)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hsq :
                  ‖u i‖ ^ (2 : ℕ) ≤
                    (((ω i : ℝ)⁻¹ * dualNorm (v i)) / A) ^ (2 : ℕ) := by
                have hnorm_nonneg : 0 ≤ ‖u i‖ := norm_nonneg _
                have hcoeff_nonneg' : 0 ≤ ((ω i : ℝ)⁻¹ * dualNorm (v i)) / A :=
                  hcoeff_nonneg i
                nlinarith [hu_norm_le i]
              exact mul_le_mul_of_nonneg_left hsq (ω i).2.le
        _ = (A⁻¹ * A⁻¹) * ∑ i, (ω i : ℝ)⁻¹ * dualNorm (v i) ^ (2 : ℕ) := by
              calc
                ∑ i, (ω i : ℝ) *
                    ((((ω i : ℝ)⁻¹ * dualNorm (v i)) / A) ^ (2 : ℕ)) =
                    ∑ i, (A⁻¹ * A⁻¹) * ((ω i : ℝ)⁻¹ * dualNorm (v i) ^ (2 : ℕ)) := by
                      refine Finset.sum_congr rfl fun i _ ↦ ?_
                      have hω0 : (ω i : ℝ) ≠ 0 := (ω i).2.ne'
                      rw [div_eq_mul_inv, pow_two, pow_two]
                      field_simp [hω0]
                _ = (A⁻¹ * A⁻¹) * ∑ i, (ω i : ℝ)⁻¹ * dualNorm (v i) ^ (2 : ℕ) := by
                      rw [Finset.mul_sum]
        _ = (A⁻¹ * A⁻¹) * A ^ (2 : ℕ) := by rw [hsum_eq]
        _ = 1 := by
              rw [pow_two]
              calc
                (A⁻¹ * A⁻¹) * (A * A) = A⁻¹ * (A⁻¹ * A) * A := by ac_rfl
                _ = A⁻¹ * 1 * A := by rw [inv_mul_cancel₀ hA]
                _ = 1 := by rw [mul_one, inv_mul_cancel₀ hA]
    have hu_ball : √(∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ)) ≤ 1 := by
      refine (Real.sqrt_le_iff.2 ?_)
      constructor
      · norm_num
      · simpa using hu_sq_le_one
    have hpair : piDualPairing v u = A := by
      calc
        piDualPairing v u =
            ∑ i, (((ω i : ℝ)⁻¹ * dualNorm (v i)) / A) * v i (x i) := by
              rw [piDualPairing_apply]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [u, map_smul]
        _ = ∑ i, (((ω i : ℝ)⁻¹ * dualNorm (v i)) / A) * dualNorm (v i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hxdual i]
        _ = ∑ i, A⁻¹ * ((ω i : ℝ)⁻¹ * dualNorm (v i) ^ (2 : ℕ)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [div_eq_mul_inv, pow_two]
              ring
        _ = A⁻¹ * ∑ i, (ω i : ℝ)⁻¹ * dualNorm (v i) ^ (2 : ℕ) := by
              rw [Finset.mul_sum]
        _ = A⁻¹ * A ^ (2 : ℕ) := by rw [hsum_eq]
        _ = A := by
              rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hA, one_mul]
    exact ⟨u, hu_ball, hpair⟩

/-- The dual norm of the inverse-square-root-weighted functional on a finite L² product is
the square root of the inverse-weighted sum of the squared factor dual norms. -/
theorem dualNorm_compositeWeightedL2PiLpPairing_eq_sqrt_sum_invWeight_mul_sq
    [∀ i, FiniteDimensional ℝ (E i)]
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) :
    dualNorm (compositeWeightedL2PiLpPairing ω v) =
      √(∑ i, (ω i : ℝ)⁻¹ * dualNorm (v i) ^ (2 : ℕ)) := by
  let A := √(∑ i, (ω i : ℝ)⁻¹ * dualNorm (v i) ^ (2 : ℕ))
  let S : Set ℝ :=
    (fun u : ∀ i, E i ↦ |piDualPairing v u|) ''
      {u | √(∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ)) ≤ 1}
  have hS_nonempty : S.Nonempty := by
    refine ⟨0, ?_⟩
    refine ⟨0, ?_, ?_⟩
    · simp [Set.mem_ofPred_eq]
    · simp [piDualPairing_apply]
  have hupper_bound :
      ∀ u : ∀ i, E i, √(∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ)) ≤ 1 → |piDualPairing v u| ≤ A := by
    intro u hu
    have htermwise :
        ∑ i, dualNorm (v i) * ‖u i‖ ≤
          √(∑ i, (dualNorm (v i) / Real.sqrt (ω i : ℝ)) ^ (2 : ℕ)) *
            √(∑ i, (Real.sqrt (ω i : ℝ) * ‖u i‖) ^ (2 : ℕ)) := by
      calc
        ∑ i, dualNorm (v i) * ‖u i‖ =
            ∑ i,
              (dualNorm (v i) / Real.sqrt (ω i : ℝ)) *
                (Real.sqrt (ω i : ℝ) * ‖u i‖) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hs : Real.sqrt (ω i : ℝ) ≠ 0 := by
                exact (Real.sqrt_pos.2 (ω i).2).ne'
              have hterm :
                  (dualNorm (v i) / Real.sqrt (ω i : ℝ)) *
                    (Real.sqrt (ω i : ℝ) * ‖u i‖) =
                    dualNorm (v i) * ‖u i‖ := by
                calc
                  (dualNorm (v i) / Real.sqrt (ω i : ℝ)) *
                      (Real.sqrt (ω i : ℝ) * ‖u i‖) =
                      dualNorm (v i) *
                        ((Real.sqrt (ω i : ℝ))⁻¹ *
                          Real.sqrt (ω i : ℝ)) * ‖u i‖ := by
                          rw [div_eq_mul_inv]
                          ac_rfl
                  _ = dualNorm (v i) * 1 * ‖u i‖ := by rw [inv_mul_cancel₀ hs]
                  _ = dualNorm (v i) * ‖u i‖ := by ring
              simpa using hterm.symm
        _ ≤ √(∑ i, (dualNorm (v i) / Real.sqrt (ω i : ℝ)) ^ (2 : ℕ)) *
              √(∑ i, (Real.sqrt (ω i : ℝ) * ‖u i‖) ^ (2 : ℕ)) := by
              simpa using
                Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
                  (fun i ↦ dualNorm (v i) / Real.sqrt (ω i : ℝ))
                  (fun i ↦ Real.sqrt (ω i : ℝ) * ‖u i‖)
    have hfirst :
        √(∑ i, (dualNorm (v i) / Real.sqrt (ω i : ℝ)) ^ (2 : ℕ)) = A := by
      unfold A
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs : Real.sqrt (ω i : ℝ) ≠ 0 := by
        exact (Real.sqrt_pos.2 (ω i).2).ne'
      have hω0 : (ω i : ℝ) ≠ 0 := (ω i).2.ne'
      rw [div_eq_mul_inv, pow_two, pow_two]
      field_simp [hs, hω0]
      rw [Real.sq_sqrt (ω i).2.le]
    have hsecond :
        √(∑ i, (Real.sqrt (ω i : ℝ) * ‖u i‖) ^ (2 : ℕ)) =
          √(∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ)) := by
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        (Real.sqrt (ω i : ℝ) * ‖u i‖) ^ (2 : ℕ) =
            (Real.sqrt (ω i : ℝ)) ^ (2 : ℕ) * ‖u i‖ ^ (2 : ℕ) := by
              rw [mul_pow]
        _ = (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ) := by
              rw [Real.sq_sqrt (ω i).2.le]
    have hpair_le : |piDualPairing v u| ≤ ∑ i, dualNorm (v i) * ‖u i‖ := by
      calc
        |piDualPairing v u| = |∑ i, v i (u i)| := by
          rw [piDualPairing_apply]
        _ ≤ ∑ i, |v i (u i)| := by
          simpa using (Finset.abs_sum_le_sum_abs (fun i ↦ v i (u i)) Finset.univ)
        _ ≤ ∑ i, dualNorm (v i) * ‖u i‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact abs_apply_le_dual_norm_mul_norm (v i) (u i)
    calc
      |piDualPairing v u| ≤
          √(∑ i, (dualNorm (v i) / Real.sqrt (ω i : ℝ)) ^ (2 : ℕ)) *
            √(∑ i, (Real.sqrt (ω i : ℝ) * ‖u i‖) ^ (2 : ℕ)) := by
              exact le_trans hpair_le htermwise
      _ = A * √(∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ)) := by rw [hfirst, hsecond]
      _ ≤ A := by
            have hA_nonneg : 0 ≤ A := Real.sqrt_nonneg _
            nlinarith
  have hS_bdd : BddAbove S := by
    refine ⟨A, ?_⟩
    rintro z ⟨u, hu, rfl⟩
    exact hupper_bound u hu
  have hupper : sSup S ≤ A := by
    refine csSup_le hS_nonempty ?_
    rintro z ⟨u, hu, rfl⟩
    exact hupper_bound u hu
  have hlower : A ≤ sSup S := by
    obtain ⟨u, hu_ball, hpair⟩ :=
      PiLp.exists_piDualPairing_weightedUnitBall_eq_weightedDualNormSum ω v
    refine le_csSup hS_bdd ?_
    refine ⟨u, hu_ball, ?_⟩
    calc
      |piDualPairing v u| = |A| := by rw [hpair]
      _ = A := abs_of_nonneg (Real.sqrt_nonneg _)
  have hsSup_eq : sSup S = A := le_antisymm hupper hlower
  calc
    dualNorm (compositeWeightedL2PiLpPairing ω v) = sSup S := by
      symm
      simpa [S] using
        PiLp.sSup_piDualPairing_weightedUnitBall_eq_dualNorm ω v
    _ = A := hsSup_eq
    _ = √(∑ i, (ω i : ℝ)⁻¹ * dualNorm (v i) ^ (2 : ℕ)) := rfl

