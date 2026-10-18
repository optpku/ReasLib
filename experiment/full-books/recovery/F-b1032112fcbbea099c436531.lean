import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b1032112fcbbea099c436531

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name








-- Declarations for this item will be appended below by the statement pipeline.

open Matrix
open WithLp (linearEquiv ofLp toLp)

noncomputable section

section

variable {ι : Type*} [Fintype ι] {p q : ENNReal}

/-  The coordinate-pairing functional on `WithLp p (ι → ℝ)` associated to `y`. -/

def recovered_0 (p : ENNReal) (y : ι → ℝ) : Module.Dual ℝ (WithLp p (ι → ℝ)) :=
  ((dotProductBilin ℝ ℝ).flip y).comp (linearEquiv p ℝ (ι → ℝ)).toLinearMap

/-  Evaluating `lpPairingDual p y` on `x` recovers the coordinate dot product. -/

example : @recovered_0 = @_root_.lpPairingDual := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (y : ι → ℝ) (x : WithLp p (ι → ℝ)) :
    lpPairingDual p y x = dotProduct (ofLp x) y := by
  first
  | exact _root_.lpPairingDual_apply
  | exact _root_.lpPairingDual_apply (y := y) (x := x)
  | solve | apply _root_.lpPairingDual_apply <;> assumption

#print axioms recovered_1

private theorem recovered_2 (t : ℝ) : Real.sign t * t = |t| := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.real_sign_mul_eq_abs")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.real_sign_mul_eq_abs") (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.real_sign_mul_eq_abs") <;> assumption

#print axioms recovered_2

private theorem recovered_3 (t : ℝ) : |Real.sign t| ≤ 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.abs_sign_le_one")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.abs_sign_le_one") (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.abs_sign_le_one") <;> assumption

#print axioms recovered_3

private theorem recovered_4
    (a : ι → ℝ) (i : ι) (hmax : ∀ j : ι, |a j| ≤ |a i|) :
    ‖toLp (⊤ : ENNReal) a‖ = |a i| := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.linf_norm_eq_abs_of_coordinate_maximizer")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.linf_norm_eq_abs_of_coordinate_maximizer") (a := a) (i := i) (hmax := hmax)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.linf_norm_eq_abs_of_coordinate_maximizer") <;> assumption

#print axioms recovered_4
section

variable [Fact (1 ≤ p)]

/-  Helper for Proposition 1.9: transporting the owner closed ball through `ofLp` rewrites the
image of `lpPairingDual p y` as the textbook coordinate unit-ball image. -/

private theorem recovered_5 (y : ι → ℝ) :
    (lpPairingDual p y) '' Metric.closedBall (0 : WithLp p (ι → ℝ)) 1 =
      (fun x : ι → ℝ ↦ dotProduct x y) '' {x | ‖toLp p x‖ ≤ 1} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.lpPairingDualClosedBallImage_eq_coordinateUnitImage")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.lpPairingDualClosedBallImage_eq_coordinateUnitImage") (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.lpPairingDualClosedBallImage_eq_coordinateUnitImage") <;> assumption

#print axioms recovered_5

private theorem recovered_6 (y : ι → ℝ) :
    sSup ((fun x : ι → ℝ ↦ dotProduct x y) '' {x | ‖toLp p x‖ ≤ 1}) =
      dualNorm (lpPairingDual p y) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.unitLpPairingSsupEqDualNormAux")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.unitLpPairingSsupEqDualNormAux") (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.unitLpPairingSsupEqDualNormAux") <;> assumption

#print axioms recovered_6

private theorem recovered_7 (y : ι → ℝ) :
    dualNorm (lpPairingDual (1 : ENNReal) y) = ‖toLp (⊤ : ENNReal) y‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.dualNorm_lpPairingDual_one_eq_linf")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.dualNorm_lpPairingDual_one_eq_linf") (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.dualNorm_lpPairingDual_one_eq_linf") <;> assumption

#print axioms recovered_7

private theorem recovered_8 (y : ι → ℝ) :
    ‖toLp (⊤ : ENNReal) (fun i : ι ↦ Real.sign (y i))‖ ≤ 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.coordinateSignVector_norm_le_one")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.coordinateSignVector_norm_le_one") (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.coordinateSignVector_norm_le_one") <;> assumption

#print axioms recovered_8

private theorem recovered_9 (y : ι → ℝ) :
    dualNorm (lpPairingDual (⊤ : ENNReal) y) = ‖toLp (1 : ENNReal) y‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.dualNorm_lpPairingDual_top_eq_l1")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.dualNorm_lpPairingDual_top_eq_l1") (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.dualNorm_lpPairingDual_top_eq_l1") <;> assumption

#print axioms recovered_9

private theorem recovered_10
    (hp : 1 < p.toReal) (y : ι → ℝ) :
    dualNorm (lpPairingDual p y) = ‖toLp (ENNReal.conjExponent p) y‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.dualNorm_lpPairingDual_eq_conjExponentLp_of_one_lt_toReal")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.dualNorm_lpPairingDual_eq_conjExponentLp_of_one_lt_toReal") (hp := hp) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.dualNorm_lpPairingDual_eq_conjExponentLp_of_one_lt_toReal") <;> assumption

#print axioms recovered_10

private theorem recovered_11 (y : ι → ℝ) :
    dualNorm (lpPairingDual p y) = ‖toLp (ENNReal.conjExponent p) y‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.dualNormLpPairingDualEqConjExponentLpNormAux")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.dualNormLpPairingDualEqConjExponentLpNormAux") (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.dualNormLpPairingDualEqConjExponentLpNormAux") <;> assumption

#print axioms recovered_11

private theorem recovered_12 (y : ι → ℝ) :
    sSup ((fun x : ι → ℝ ↦ dotProduct x y) '' {x | ‖toLp p x‖ ≤ 1}) =
      ‖toLp (ENNReal.conjExponent p) y‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.unitLpPairingSsupEqConjExponentLpNormAux")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.unitLpPairingSsupEqConjExponentLpNormAux") (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.unitLpPairingSsupEqConjExponentLpNormAux") <;> assumption

#print axioms recovered_12

theorem recovered_13 (y : ι → ℝ) :
    dualNorm (lpPairingDual p y) = ‖toLp (ENNReal.conjExponent p) y‖ := by
  first
  | exact _root_.dualNorm_lpPairingDual_eq_conjExponent_lp_norm
  | exact _root_.dualNorm_lpPairingDual_eq_conjExponent_lp_norm (y := y)
  | solve | apply _root_.dualNorm_lpPairingDual_eq_conjExponent_lp_norm <;> assumption

#print axioms recovered_13

theorem recovered_14 (y : ι → ℝ) :
    sSup ((fun x : ι → ℝ ↦ dotProduct x y) '' {x | ‖toLp p x‖ ≤ 1}) =
      dualNorm (lpPairingDual p y) := by
  first
  | exact _root_.unit_lp_pairing_sSup_eq_dualNorm
  | exact _root_.unit_lp_pairing_sSup_eq_dualNorm (y := y)
  | solve | apply _root_.unit_lp_pairing_sSup_eq_dualNorm <;> assumption

#print axioms recovered_14

theorem recovered_15 (y : ι → ℝ) :
    sSup ((fun x : ι → ℝ ↦ dotProduct x y) '' {x | ‖toLp p x‖ ≤ 1}) =
      ‖toLp (ENNReal.conjExponent p) y‖ := by
  first
  | exact _root_.unit_lp_pairing_sSup_eq_conjExponent_lp_norm
  | exact _root_.unit_lp_pairing_sSup_eq_conjExponent_lp_norm (y := y)
  | solve | apply _root_.unit_lp_pairing_sSup_eq_conjExponent_lp_norm <;> assumption

#print axioms recovered_15
end

namespace ENNReal.HolderConjugate

/-  A Hölder-conjugate pair canonically supplies the lower bound `1 ≤ p`. -/

theorem recovered_16 (hpq : ENNReal.HolderConjugate p q) : 1 ≤ p := by
  first
  | exact _root_.ENNReal.HolderConjugate.oneLeLeft
  | exact _root_.ENNReal.HolderConjugate.oneLeLeft (hpq := hpq)
  | solve | apply _root_.ENNReal.HolderConjugate.oneLeLeft <;> assumption

#print axioms ENNReal.HolderConjugate.recovered_16
abbrev oneLeLeft := @ENNReal.HolderConjugate.recovered_16

abbrev recovered_17 (hpq : ENNReal.HolderConjugate p q) : Fact (1 ≤ p) :=
  ⟨oneLeLeft hpq⟩

/-  A Hölder-conjugate pair canonically supplies the lower bound `1 ≤ q`. -/

example : @ENNReal.HolderConjugate.recovered_17 = @_root_.ENNReal.HolderConjugate.factOneLeLeft := rfl
#print axioms ENNReal.HolderConjugate.recovered_17

theorem recovered_18 (hpq : ENNReal.HolderConjugate p q) : 1 ≤ q := by
  first
  | exact _root_.ENNReal.HolderConjugate.oneLeRight
  | exact _root_.ENNReal.HolderConjugate.oneLeRight (hpq := hpq)
  | solve | apply _root_.ENNReal.HolderConjugate.oneLeRight <;> assumption

#print axioms ENNReal.HolderConjugate.recovered_18
abbrev oneLeRight := @ENNReal.HolderConjugate.recovered_18

abbrev recovered_19 (hpq : ENNReal.HolderConjugate p q) : Fact (1 ≤ q) :=
  ⟨oneLeRight hpq⟩


example : @ENNReal.HolderConjugate.recovered_19 = @_root_.ENNReal.HolderConjugate.factOneLeRight := rfl
#print axioms ENNReal.HolderConjugate.recovered_19
end ENNReal.HolderConjugate


private theorem recovered_20
    (hpq : ENNReal.HolderConjugate p q) : ENNReal.conjExponent p = q := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.conjExponent_eq_of_holderConjugate")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.conjExponent_eq_of_holderConjugate") (hpq := hpq)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9.0.conjExponent_eq_of_holderConjugate") <;> assumption

#print axioms recovered_20
abbrev conjExponent_eq_of_holderConjugate := @recovered_20

abbrev recovered_21
    (hpq : ENNReal.HolderConjugate p q) (y : ι → ℝ) := by
  letI : Fact (1 ≤ p) := ENNReal.HolderConjugate.factOneLeLeft hpq
  have hcanon : dualNorm (lpPairingDual p y) = ‖toLp (ENNReal.conjExponent p) y‖ :=
    dualNorm_lpPairingDual_eq_conjExponent_lp_norm y
  simpa [conjExponent_eq_of_holderConjugate hpq] using hcanon

/-  The supremum of the coordinate pairing over the closed `l_p` unit ball is the conjugate
`l_q` norm. -/

example : @recovered_21 = @_root_.dualNorm_lpPairingDual_eq_conjugate_lp_norm := rfl
#print axioms recovered_21

theorem recovered_22
    (hpq : ENNReal.HolderConjugate p q) (y : ι → ℝ) :
    sSup ((fun x : ι → ℝ ↦ dotProduct x y) '' {x | ‖toLp p x‖ ≤ 1}) =
      ‖toLp q y‖ := by
  first
  | exact _root_.unit_lp_pairing_sSup_eq_conjugate_lp_norm
  | exact _root_.unit_lp_pairing_sSup_eq_conjugate_lp_norm (hpq := hpq) (y := y)
  | solve | apply _root_.unit_lp_pairing_sSup_eq_conjugate_lp_norm <;> assumption

#print axioms recovered_22
end


end


end Recovery_F_b1032112fcbbea099c436531
