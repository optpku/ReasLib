import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_11
import ReasLib.Analysis.Normed.Dual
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

/-  The coordinatewise pairing functional associated to a finite family of linear functionals on
the product `∏ i, E i`. -/

def recovered_0
    (v : ∀ i, Module.Dual ℝ (E i)) : Module.Dual ℝ (∀ i, E i) :=
  ∑ i, (v i).comp (LinearMap.proj i)

/-  Evaluation of `piDualPairing` is the coordinatewise sum of the factor
functionals. -/

example : @recovered_0 = @_root_.piDualPairing := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (v : ∀ i, Module.Dual ℝ (E i)) (u : ∀ i, E i) :
    piDualPairing v u = ∑ i, v i (u i) := by
  first
  | exact _root_.piDualPairing_apply
  | exact _root_.piDualPairing_apply (v := v) (u := u)
  | solve | apply _root_.piDualPairing_apply <;> assumption

#print axioms recovered_1

abbrev recovered_2 (ω : ι → Set.Ioi (0 : ℝ)) (i : ι) : ℝ := ω i


example : @recovered_2 = @_root_.positiveWeight := rfl
#print axioms recovered_2
omit [Fintype ι] in
/-  Each `positiveWeight ω i` is strictly positive. -/

theorem recovered_3 (ω : ι → Set.Ioi (0 : ℝ)) (i : ι) :
    0 < positiveWeight ω i := by
  first
  | exact _root_.positiveWeight_pos
  | exact _root_.positiveWeight_pos (ω := ω) (i := i)
  | solve | apply _root_.positiveWeight_pos <;> assumption

#print axioms recovered_3

abbrev recovered_4
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) :
    Module.Dual ℝ (PiLp (2 : ENNReal) E) :=
  (piDualPairing (fun i ↦ (Real.sqrt (positiveWeight ω i))⁻¹ • v i)).comp
    (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E).toLinearEquiv.toLinearMap

/-  Evaluation of `compositeWeightedL2PiLpPairing` is the inverse-square-root-weighted sum of the
factor pairings. -/

example : @recovered_4 = @_root_.compositeWeightedL2PiLpPairing := rfl
#print axioms recovered_4

@[simp] theorem recovered_5
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) (x : PiLp (2 : ENNReal) E) :
    compositeWeightedL2PiLpPairing ω v x =
      ∑ i, (Real.sqrt (positiveWeight ω i))⁻¹ * v i (x i) := by
  first
  | exact _root_.compositeWeightedL2PiLpPairing_apply
  | exact _root_.compositeWeightedL2PiLpPairing_apply (ω := ω) (v := v) (x := x)
  | solve | apply _root_.compositeWeightedL2PiLpPairing_apply <;> assumption

#print axioms recovered_5

@[simp] theorem recovered_6
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) (u : ∀ i, E i) :
    compositeWeightedL2PiLpPairing ω v (compositeWeightedL2LinearEquivToPiLp ω u) =
      piDualPairing v u := by
  first
  | exact _root_.compositeWeightedL2PiLpPairing_apply_bridge
  | exact _root_.compositeWeightedL2PiLpPairing_apply_bridge (ω := ω) (v := v) (u := u)
  | solve | apply _root_.compositeWeightedL2PiLpPairing_apply_bridge <;> assumption

#print axioms recovered_6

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

#print axioms recovered_7
end

section

variable {ι : Type u} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, NormedSpace ℝ (E i)]

/-  A weighted `l_2` unit vector realizes the inverse-weighted quadratic dual-norm sum. -/

private lemma recovered_8
    [∀ i, FiniteDimensional ℝ (E i)]
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) :
    let A := √(∑ i, (positiveWeight ω i)⁻¹ * dualNorm (v i) ^ (2 : ℕ))
    ∃ u : ∀ i, E i, compositeWeightedL2Norm ω u ≤ 1 ∧ piDualPairing v u = A := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_11.0.exists_compositeWeightedL2UnitBall_piDualPairing_eq_weightedDualNormSum")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_11.0.exists_compositeWeightedL2UnitBall_piDualPairing_eq_weightedDualNormSum") (ω := ω) (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_11.0.exists_compositeWeightedL2UnitBall_piDualPairing_eq_weightedDualNormSum") <;> assumption

#print axioms recovered_8

theorem recovered_9
    [∀ i, FiniteDimensional ℝ (E i)]
    (ω : ι → Set.Ioi (0 : ℝ)) (v : ∀ i, Module.Dual ℝ (E i)) :
    dualNorm (compositeWeightedL2PiLpPairing ω v) =
      √(∑ i, (positiveWeight ω i)⁻¹ * dualNorm (v i) ^ (2 : ℕ)) := by
  first
  | exact _root_.dualNorm_compositeWeightedL2PiLpPairing_eq_sqrt_sum_invWeight_mul_sq
  | exact _root_.dualNorm_compositeWeightedL2PiLpPairing_eq_sqrt_sum_invWeight_mul_sq (ω := ω) (v := v)
  | solve | apply _root_.dualNorm_compositeWeightedL2PiLpPairing_eq_sqrt_sum_invWeight_mul_sq <;> assumption

#print axioms recovered_9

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

#print axioms recovered_10
end


end


end Recovery_F_58eb0aed5eae967f35538fe9
