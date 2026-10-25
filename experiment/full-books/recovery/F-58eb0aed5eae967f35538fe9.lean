import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_11
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_37
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_42
import ReasLib.Analysis.Normed.Dual
import ReasLib.Analysis.Normed.Lp.WeightedDual
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_58eb0aed5eae967f35538fe9

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




open scoped BigOperators

noncomputable section

universe u

section

variable {ι : Type u} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, NormedSpace ℝ (E i)]

                                                                                                
                          

def recovered_0
    (v : ∀ i, Module.Dual ℝ (E i)) : Module.Dual ℝ (∀ i, E i) :=
  ∑ i, (v i).comp (LinearMap.proj i)

                                                                         
               

example : @recovered_0 = (by first | exact @_root_.piDualPairing | (apply _root_.piDualPairing <;> assumption) | (intros; apply _root_.piDualPairing <;> assumption)) := rfl
#print axioms recovered_0
abbrev piDualPairing
    (v : ∀ i, Module.Dual ℝ (E i)) : Module.Dual ℝ (∀ i, E i) :=
  ∑ i, (v i).comp (LinearMap.proj i)

                                                                         
               

@[simp] theorem recovered_1
    (v : ∀ i, Module.Dual ℝ (E i)) (u : ∀ i, E i) :
    piDualPairing v u = ∑ i, v i (u i) := by
  first
  | exact _root_.piDualPairing_apply
  | exact _root_.piDualPairing_apply (v := v) (u := u)
  | solve | apply _root_.piDualPairing_apply <;> assumption
  | solve | symm; apply _root_.piDualPairing_apply <;> assumption

#print axioms recovered_1
alias «piDualPairing_apply» := recovered_1

abbrev recovered_2 (ω : ι → Set.Ioi (0 : ℝ)) (i : ι) : ℝ := ω i


example : @recovered_2 = (by first | exact @_root_.positiveWeight | (apply _root_.positiveWeight <;> assumption) | (intros; apply _root_.positiveWeight <;> assumption)) := rfl
#print axioms recovered_2
abbrev positiveWeight (ω : ι → Set.Ioi (0 : ℝ)) (i : ι) : ℝ := ω i

omit [Fintype ι] in
                                                      

theorem recovered_3 (ω : ι → Set.Ioi (0 : ℝ)) (i : ι) :
    0 < positiveWeight ω i := by
  first
  | exact _root_.positiveWeight_pos
  | exact _root_.positiveWeight_pos (ω := ω) (i := i)
  | solve | apply _root_.positiveWeight_pos <;> assumption
  | solve | symm; apply _root_.positiveWeight_pos <;> assumption

#print axioms recovered_3
alias «positiveWeight_pos» := recovered_3

abbrev recovered_4
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) :
    Module.Dual ℝ (PiLp (2 : ENNReal) E) :=
  (piDualPairing (fun i ↦ (Real.sqrt (positiveWeight ω i))⁻¹ • v i)).comp
    (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E).toLinearEquiv.toLinearMap

                                                                                                 
                   

example : @recovered_4 = (by first | exact @_root_.compositeWeightedL2PiLpPairing | (apply _root_.compositeWeightedL2PiLpPairing <;> assumption) | (intros; apply _root_.compositeWeightedL2PiLpPairing <;> assumption)) := rfl
#print axioms recovered_4
abbrev compositeWeightedL2PiLpPairing
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) :
    Module.Dual ℝ (PiLp (2 : ENNReal) E) :=
  (piDualPairing (fun i ↦ (Real.sqrt (positiveWeight ω i))⁻¹ • v i)).comp
    (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E).toLinearEquiv.toLinearMap

                                                                                                 
                   

@[simp] theorem recovered_5
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) (x : PiLp (2 : ENNReal) E) :
    compositeWeightedL2PiLpPairing ω v x =
      ∑ i, (Real.sqrt (positiveWeight ω i))⁻¹ * v i (x i) := by
  first
  | exact _root_.compositeWeightedL2PiLpPairing_apply
  | exact _root_.compositeWeightedL2PiLpPairing_apply (ω := ω) (v := v) (x := x)
  | solve | apply _root_.compositeWeightedL2PiLpPairing_apply <;> assumption
  | solve | symm; apply _root_.compositeWeightedL2PiLpPairing_apply <;> assumption

#print axioms recovered_5
alias «compositeWeightedL2PiLpPairing_apply» := recovered_5

@[simp] theorem recovered_6
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) (u : ∀ i, E i) :
    compositeWeightedL2PiLpPairing ω v (compositeWeightedL2LinearEquivToPiLp ω u) =
      piDualPairing v u := by
  first
  | exact _root_.compositeWeightedL2PiLpPairing_apply_bridge
  | exact _root_.compositeWeightedL2PiLpPairing_apply_bridge (ω := ω) (v := v) (u := u)
  | solve | apply _root_.compositeWeightedL2PiLpPairing_apply_bridge <;> assumption
  | solve | symm; apply _root_.compositeWeightedL2PiLpPairing_apply_bridge <;> assumption

#print axioms recovered_6
alias «compositeWeightedL2PiLpPairing_apply_bridge» := recovered_6

theorem recovered_7
    [FiniteDimensional ℝ (PiLp (2 : ENNReal) E)]
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) :
    sSup ((fun u : ∀ i, E i ↦ |piDualPairing v u|) ''
      {u | compositeWeightedL2Norm ω u ≤ 1}) =
      dualNorm (compositeWeightedL2PiLpPairing ω v) := by
  first
  | exact _root_.unit_piDualPairing_sSup_eq_dualNorm_compositeWeightedL2PiLpPairing
  | exact _root_.unit_piDualPairing_sSup_eq_dualNorm_compositeWeightedL2PiLpPairing (ω := ω) (v := v)
  | solve | apply _root_.unit_piDualPairing_sSup_eq_dualNorm_compositeWeightedL2PiLpPairing <;> assumption
  | solve | symm; apply _root_.unit_piDualPairing_sSup_eq_dualNorm_compositeWeightedL2PiLpPairing <;> assumption

#print axioms recovered_7
alias «unit_piDualPairing_sSup_eq_dualNorm_compositeWeightedL2PiLpPairing» := recovered_7
end

section

variable {ι : Type u} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, NormedSpace ℝ (E i)]

                                                                                          

private lemma recovered_8
    [∀ i, FiniteDimensional ℝ (E i)]
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) :
    let A := √(∑ i, (positiveWeight ω i)⁻¹ * dualNorm (v i) ^ (2 : ℕ))
    ∃ u : ∀ i, E i, compositeWeightedL2Norm ω u ≤ 1 ∧ piDualPairing v u = A := by
  classical
  let A := √(∑ i, (positiveWeight ω i)⁻¹ * dualNorm (v i) ^ (2 : ℕ))
  by_cases hA : A = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [compositeWeightedL2Norm_def]
      simp
    · simp [A, hA, piDualPairing_apply]
  · choose x hxball hxdual using fun i ↦ exists_dualNorm_eq_apply (v i)
    let u : ∀ i, E i := fun i ↦ (((positiveWeight ω i)⁻¹ * dualNorm (v i)) / A) • x i
    have hA_pos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA)
    have hcoeff_nonneg : ∀ i : ι, 0 ≤ ((positiveWeight ω i)⁻¹ * dualNorm (v i)) / A := by
      intro i
      have hω_nonneg : 0 ≤ (positiveWeight ω i)⁻¹ := inv_nonneg.mpr (positiveWeight_pos ω i).le
      have hv_nonneg : 0 ≤ dualNorm (v i) := by
        rw [dualNorm_eq_toContinuousLinearMap_norm]
        exact norm_nonneg _
      exact div_nonneg (mul_nonneg hω_nonneg hv_nonneg) hA_pos.le
    have hu_norm_le : ∀ i : ι, ‖u i‖ ≤ ((positiveWeight ω i)⁻¹ * dualNorm (v i)) / A := by
      intro i
      have hcoeff_abs :
          |((positiveWeight ω i)⁻¹ * dualNorm (v i) / A)| =
            ((positiveWeight ω i)⁻¹ * dualNorm (v i) / A) := abs_of_nonneg (hcoeff_nonneg i)
      calc
        ‖u i‖ = |((positiveWeight ω i)⁻¹ * dualNorm (v i) / A)| * ‖x i‖ := by
          change ‖(((positiveWeight ω i)⁻¹ * dualNorm (v i)) / A) • x i‖ =
              |((positiveWeight ω i)⁻¹ * dualNorm (v i) / A)| * ‖x i‖
          rw [norm_smul, Real.norm_eq_abs]
        _ = (((positiveWeight ω i)⁻¹ * dualNorm (v i)) / A) * ‖x i‖ := by rw [hcoeff_abs]
        _ ≤ (((positiveWeight ω i)⁻¹ * dualNorm (v i)) / A) * 1 := by
          exact mul_le_mul_of_nonneg_left (hxball i) (hcoeff_nonneg i)
        _ = ((positiveWeight ω i)⁻¹ * dualNorm (v i)) / A := by ring
    have hsum_nonneg : 0 ≤ ∑ i, (positiveWeight ω i)⁻¹ * dualNorm (v i) ^ (2 : ℕ) := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      exact mul_nonneg (inv_nonneg.mpr (positiveWeight_pos ω i).le) (sq_nonneg _)
    have hsum_eq :
        ∑ i, (positiveWeight ω i)⁻¹ * dualNorm (v i) ^ (2 : ℕ) = A ^ (2 : ℕ) := by
      dsimp [A]
      symm
      exact Real.sq_sqrt hsum_nonneg
    have hu_sq_le_one : ∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ) ≤ 1 := by
      calc
        ∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ) ≤
            ∑ i, positiveWeight ω i *
              ((((positiveWeight ω i)⁻¹ * dualNorm (v i)) / A) ^ (2 : ℕ)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hsq :
                  ‖u i‖ ^ (2 : ℕ) ≤
                    (((positiveWeight ω i)⁻¹ * dualNorm (v i)) / A) ^ (2 : ℕ) := by
                have hnorm_nonneg : 0 ≤ ‖u i‖ := norm_nonneg _
                have hcoeff_nonneg' : 0 ≤ ((positiveWeight ω i)⁻¹ * dualNorm (v i)) / A :=
                  hcoeff_nonneg i
                nlinarith [hu_norm_le i]
              exact mul_le_mul_of_nonneg_left hsq (positiveWeight_pos ω i).le
        _ = (A⁻¹ * A⁻¹) * ∑ i, (positiveWeight ω i)⁻¹ * dualNorm (v i) ^ (2 : ℕ) := by
              calc
                ∑ i, positiveWeight ω i *
                    ((((positiveWeight ω i)⁻¹ * dualNorm (v i)) / A) ^ (2 : ℕ)) =
                    ∑ i, (A⁻¹ * A⁻¹) * ((positiveWeight ω i)⁻¹ * dualNorm (v i) ^ (2 : ℕ)) := by
                      refine Finset.sum_congr rfl fun i _ ↦ ?_
                      have hω0 : positiveWeight ω i ≠ 0 := (positiveWeight_pos ω i).ne'
                      rw [div_eq_mul_inv, pow_two, pow_two]
                      field_simp [hω0]
                _ = (A⁻¹ * A⁻¹) * ∑ i, (positiveWeight ω i)⁻¹ * dualNorm (v i) ^ (2 : ℕ) := by
                      rw [Finset.mul_sum]
        _ = (A⁻¹ * A⁻¹) * A ^ (2 : ℕ) := by rw [hsum_eq]
        _ = 1 := by
              rw [pow_two]
              calc
                (A⁻¹ * A⁻¹) * (A * A) = A⁻¹ * (A⁻¹ * A) * A := by ac_rfl
                _ = A⁻¹ * 1 * A := by rw [inv_mul_cancel₀ hA]
                _ = 1 := by rw [mul_one, inv_mul_cancel₀ hA]
    have hu_ball : compositeWeightedL2Norm ω u ≤ 1 := by
      rw [compositeWeightedL2Norm_def]
      refine (Real.sqrt_le_iff.2 ?_)
      constructor
      · norm_num
      · simpa using hu_sq_le_one
    have hpair : piDualPairing v u = A := by
      calc
        piDualPairing v u =
            ∑ i, (((positiveWeight ω i)⁻¹ * dualNorm (v i)) / A) * v i (x i) := by
              rw [piDualPairing_apply]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [u, map_smul]
        _ = ∑ i, (((positiveWeight ω i)⁻¹ * dualNorm (v i)) / A) * dualNorm (v i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hxdual i]
        _ = ∑ i, A⁻¹ * ((positiveWeight ω i)⁻¹ * dualNorm (v i) ^ (2 : ℕ)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [div_eq_mul_inv, pow_two]
              ring
        _ = A⁻¹ * ∑ i, (positiveWeight ω i)⁻¹ * dualNorm (v i) ^ (2 : ℕ) := by
              rw [Finset.mul_sum]
        _ = A⁻¹ * A ^ (2 : ℕ) := by rw [hsum_eq]
        _ = A := by
              rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hA, one_mul]
    exact ⟨u, hu_ball, hpair⟩
#print axioms recovered_8
alias «exists_compositeWeightedL2UnitBall_piDualPairing_eq_weightedDualNormSum» := recovered_8

theorem recovered_9
    [∀ i, FiniteDimensional ℝ (E i)]
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) :
    dualNorm (compositeWeightedL2PiLpPairing ω v) =
      √(∑ i, (positiveWeight ω i)⁻¹ * dualNorm (v i) ^ (2 : ℕ)) := by
  first
  | exact _root_.dualNorm_compositeWeightedL2PiLpPairing_eq_sqrt_sum_invWeight_mul_sq
  | exact _root_.dualNorm_compositeWeightedL2PiLpPairing_eq_sqrt_sum_invWeight_mul_sq (ω := ω) (v := v)
  | solve | apply _root_.dualNorm_compositeWeightedL2PiLpPairing_eq_sqrt_sum_invWeight_mul_sq <;> assumption
  | solve | symm; apply _root_.dualNorm_compositeWeightedL2PiLpPairing_eq_sqrt_sum_invWeight_mul_sq <;> assumption

#print axioms recovered_9
alias «dualNorm_compositeWeightedL2PiLpPairing_eq_sqrt_sum_invWeight_mul_sq» := recovered_9

theorem recovered_10
    [∀ i, FiniteDimensional ℝ (E i)]
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) :
    sSup ((fun u : ∀ i, E i ↦ |piDualPairing v u|) ''
      {u | compositeWeightedL2Norm ω u ≤ 1}) =
      √(∑ i, (positiveWeight ω i)⁻¹ * dualNorm (v i) ^ (2 : ℕ)) := by
  first
  | exact _root_.unit_piDualPairing_sSup_eq_sqrt_sum_invWeight_mul_sq
  | exact _root_.unit_piDualPairing_sSup_eq_sqrt_sum_invWeight_mul_sq (ω := ω) (v := v)
  | solve | apply _root_.unit_piDualPairing_sSup_eq_sqrt_sum_invWeight_mul_sq <;> assumption
  | solve | symm; apply _root_.unit_piDualPairing_sSup_eq_sqrt_sum_invWeight_mul_sq <;> assumption

#print axioms recovered_10
alias «unit_piDualPairing_sSup_eq_sqrt_sum_invWeight_mul_sq» := recovered_10
end


end


end Recovery_F_58eb0aed5eae967f35538fe9
