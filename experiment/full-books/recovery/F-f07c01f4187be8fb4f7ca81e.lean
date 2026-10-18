import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f07c01f4187be8fb4f7ca81e

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name







-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

section

open Asymptotics Topology
open scoped Gradient
open WithLp (ofLp toLp)

variable {n : ℕ} {p : ℝ}

local notation "E" => WithLp (ENNReal.ofReal p) (Fin n → ℝ)

/-  The half-squared `ℓ_p` norm on the canonical `WithLp (ENNReal.ofReal p) (Fin n → ℝ)` model of
`ℝ^n`. -/

def recovered_0 (n : ℕ) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    WithLp (ENNReal.ofReal p) (Fin n → ℝ) → ℝ :=
  fun z ↦ ‖z‖ ^ (2 : ℕ) / 2

/-  Helper for Proposition 5.5: `halfSquaredLpNorm` unfolds to the half-squared ambient norm. -/

example : @recovered_0 = @_root_.halfSquaredLpNorm := rfl
#print axioms recovered_0
abbrev halfSquaredLpNorm := @recovered_0

@[simp] theorem recovered_1 [Fact (1 ≤ ENNReal.ofReal p)] (x : E) :
    halfSquaredLpNorm n p x = ‖x‖ ^ (2 : ℕ) / 2 := by
  first
  | exact _root_.halfSquaredLpNorm_apply
  | exact _root_.halfSquaredLpNorm_apply (x := x)
  | solve | apply _root_.halfSquaredLpNorm_apply <;> assumption

#print axioms recovered_1

private theorem recovered_2 (hp : 2 ≤ p) : 1 ≤ ENNReal.ofReal p := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.one_le_ofReal_of_two_le")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.one_le_ofReal_of_two_le") (hp := hp)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.one_le_ofReal_of_two_le") <;> assumption

#print axioms recovered_2
abbrev one_le_ofReal_of_two_le := @recovered_2

private instance recovered_3 (hp : 2 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨one_le_ofReal_of_two_le hp⟩

/-  Helper for Proposition 5.5: the canonical `p = 2` exponent satisfies the `WithLp`
typeclass side condition. -/

example : @recovered_3 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.factOneLeOfRealOfTwoLe") := rfl
#print axioms recovered_3
abbrev factOneLeOfRealOfTwoLe := @recovered_3

private instance recovered_4 : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) :=
  ⟨by norm_num⟩

/-  Helper for Proposition 5.5: on a real inner product space, the half-squared norm has
gradient `x`. -/

example : @recovered_4 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.factOneLeOfRealTwo") := rfl
#print axioms recovered_4
abbrev factOneLeOfRealTwo := @recovered_4

private theorem recovered_5 {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (x : F) :
    HasGradientAt (fun y : F ↦ ‖y‖ ^ (2 : ℕ) / 2) x x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.hasGradientAt_halfSquaredNorm")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.hasGradientAt_halfSquaredNorm") (F := F) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.hasGradientAt_halfSquaredNorm") <;> assumption

#print axioms recovered_5

private theorem recovered_6 {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] :
    is_l_smooth_on (fun y : F ↦ ‖y‖ ^ (2 : ℕ) / 2) Set.univ 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredNorm_isLSmooth_inner")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredNorm_isLSmooth_inner") (F := F)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredNorm_isLSmooth_inner") <;> assumption

#print axioms recovered_6

private theorem recovered_7
    (x : WithLp (2 : ENNReal) (Fin n → ℝ)) :
    ‖x‖ ^ (2 : ℕ) = ∑ i : Fin n, ‖x i‖ ^ (2 : ℕ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.withLpOfRealTwo_norm_sq_eq_sum")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.withLpOfRealTwo_norm_sq_eq_sum") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.withLpOfRealTwo_norm_sq_eq_sum") <;> assumption

#print axioms recovered_7

private theorem recovered_8 {n : ℕ} {q : ENNReal}
    [Fact (1 ≤ q)]
    (hq : q = (2 : ENNReal)) :
    is_l_smooth_on (fun y : WithLp q (Fin n → ℝ) ↦ ‖y‖ ^ (2 : ℕ) / 2) Set.univ 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredNorm_withLpExponentEqTwo_isLSmooth")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredNorm_withLpExponentEqTwo_isLSmooth") (n := n) (q := q) (hq := hq)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredNorm_withLpExponentEqTwo_isLSmooth") <;> assumption

#print axioms recovered_8

private theorem recovered_9 :
    is_l_smooth_on (halfSquaredLpNorm n (2 : ℝ)) Set.univ 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_two_isLSmooth")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_two_isLSmooth") <;> assumption

#print axioms recovered_9

private def recovered_10 [Fact (1 ≤ ENNReal.ofReal p)] (x : E) : Fin n → ℝ :=
  if x = 0 then 0 else fun i ↦ ‖x‖ ^ (2 - p) * Real.sign (x i) * |x i| ^ (p - 1)

/-  Helper for Proposition 5.5: the duality vector vanishes at the singular point `x = 0`. -/

example : @recovered_10 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector") := rfl
#print axioms recovered_10
abbrev halfSquaredLpNormDualVector := @recovered_10

@[simp] private theorem recovered_11 [Fact (1 ≤ ENNReal.ofReal p)] :
    halfSquaredLpNormDualVector (0 : E) = 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_zero")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_zero") <;> assumption

#print axioms recovered_11

private theorem recovered_12 [Fact (1 ≤ ENNReal.ofReal p)]
    (x : E) (hx : x ≠ 0) :
    halfSquaredLpNormDualVector x =
      fun i ↦ ‖x‖ ^ (2 - p) * Real.sign (x i) * |x i| ^ (p - 1) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_eq_of_ne_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_eq_of_ne_zero") (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_eq_of_ne_zero") <;> assumption

#print axioms recovered_12

private theorem recovered_13 [Fact (1 ≤ ENNReal.ofReal p)]
    (x : E) (hx : x ≠ 0) (i : Fin n) :
    halfSquaredLpNormDualVector x i =
      ‖x‖ ^ (2 - p) * Real.sign (x i) * |x i| ^ (p - 1) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_apply_of_ne_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_apply_of_ne_zero") (x := x) (hx := hx) (i := i)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_apply_of_ne_zero") <;> assumption

#print axioms recovered_13

private theorem recovered_14 [Fact (1 ≤ ENNReal.ofReal p)]
    (a : ℝ) (x : E) :
    halfSquaredLpNormDualVector (a • x) = a • halfSquaredLpNormDualVector x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_map_smul")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_map_smul") (a := a) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_map_smul") <;> assumption

#print axioms recovered_14

private theorem recovered_15 (t : ℝ) : |Real.sign t| ≤ 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.abs_real_sign_le_one")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.abs_real_sign_le_one") (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.abs_real_sign_le_one") <;> assumption

#print axioms recovered_15

private theorem recovered_16 (q : ENNReal) (u v : Fin n → ℝ) :
    lpPairingDual q u - lpPairingDual q v = lpPairingDual q (u - v) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.lpPairingDual_sub_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.lpPairingDual_sub_eq") (q := q) (u := u) (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.lpPairingDual_sub_eq") <;> assumption

#print axioms recovered_16

private theorem recovered_17 (q : ENNReal) [Fact (1 ≤ q)] (u v : Fin n → ℝ) :
    ‖LinearMap.toContinuousLinearMap (lpPairingDual q u) -
        LinearMap.toContinuousLinearMap (lpPairingDual q v)‖ =
      ‖toLp (ENNReal.conjExponent q) (u - v)‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.lpPairingDual_sub_norm_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.lpPairingDual_sub_norm_eq") (q := q) (u := u) (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.lpPairingDual_sub_norm_eq") <;> assumption

#print axioms recovered_17

private theorem recovered_18 [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 2 ≤ p) (x : E) :
    ‖toLp (ENNReal.conjExponent (ENNReal.ofReal p)) (halfSquaredLpNormDualVector x)‖ = ‖x‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_conjExponent_norm_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_conjExponent_norm_eq") (hp := hp) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_conjExponent_norm_eq") <;> assumption

#print axioms recovered_18

private theorem recovered_19 [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 2 ≤ p) (x : E) :
    ‖LinearMap.toContinuousLinearMap
        (lpPairingDual (ENNReal.ofReal p)
          (halfSquaredLpNormDualVector x))‖ ≤ ‖x‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_pairingOpNorm_le")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_pairingOpNorm_le") (hp := hp) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_pairingOpNorm_le") <;> assumption

#print axioms recovered_19

private theorem recovered_20 {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    HasFDerivAt (fun y : F ↦ ‖y‖ ^ (2 : ℕ) / 2) (0 : F →L[ℝ] ℝ) 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredNorm_hasFDerivAt_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredNorm_hasFDerivAt_zero") (F := F)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredNorm_hasFDerivAt_zero") <;> assumption

#print axioms recovered_20

private theorem recovered_21 [Fact (1 ≤ ENNReal.ofReal p)]
    (hp_pos : 0 < p) (x : E) :
    halfSquaredLpNorm n p x = (1 / 2 : ℝ) * (∑ i : Fin n, |x i| ^ p) ^ (2 / p) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_eq_coordinateFormula")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_eq_coordinateFormula") (hp_pos := hp_pos) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_eq_coordinateFormula") <;> assumption

#print axioms recovered_21

private theorem recovered_22 [Fact (1 ≤ ENNReal.ofReal p)]
    (hp_pos : 0 < p) {x : E} (hx : x ≠ 0) :
    ∑ i : Fin n, |x i| ^ p ≠ 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.sumAbsRpow_ne_zero_of_ne_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.sumAbsRpow_ne_zero_of_ne_zero") (hp_pos := hp_pos) (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.sumAbsRpow_ne_zero_of_ne_zero") <;> assumption

#print axioms recovered_22

private theorem recovered_23 [Fact (1 ≤ ENNReal.ofReal p)]
    (hp_gt : 2 < p) {x : E} (hx : x ≠ 0) :
    (∑ i : Fin n, |x i| ^ p) ^ (2 / p - 1) = ‖x‖ ^ (2 - p) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.coordinatePowerFactor_eq_normFactor")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.coordinatePowerFactor_eq_normFactor") (hp_gt := hp_gt) (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.coordinatePowerFactor_eq_normFactor") <;> assumption

#print axioms recovered_23

private theorem recovered_24 [Fact (1 ≤ ENNReal.ofReal p)]
    (hp_gt : 2 < p) (t : ℝ) :
    |t| ^ (p - 2) * t = Real.sign t * |t| ^ (p - 1) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.absRpow_mul_eq_sign_mul_absRpow")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.absRpow_mul_eq_sign_mul_absRpow") (hp_gt := hp_gt) (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.absRpow_mul_eq_sign_mul_absRpow") <;> assumption

#print axioms recovered_24

private theorem recovered_25 [Fact (1 ≤ ENNReal.ofReal p)]
    (hp_gt : 2 < p) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sign u * |u| ^ (p - 1))
      ((p - 1) * |t| ^ (p - 2)) t := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.hasDerivAt_sign_mul_absRpow")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.hasDerivAt_sign_mul_absRpow") (hp_gt := hp_gt) (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.hasDerivAt_sign_mul_absRpow") <;> assumption

#print axioms recovered_25

private theorem recovered_26 [Fact (1 ≤ ENNReal.ofReal p)]
    (hp_gt : 2 < p) (ξ v : E) :
    ∑ i : Fin n, |ξ i| ^ (p - 2) * |v i| ^ (2 : ℝ) ≤
      (∑ i : Fin n, |ξ i| ^ p) ^ ((p - 2) / p) *
        (∑ i : Fin n, |v i| ^ p) ^ (2 / p) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.weightedCoordinateQuadratic_le_lpNorm_sq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.weightedCoordinateQuadratic_le_lpNorm_sq") (hp_gt := hp_gt) (ξ := ξ) (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.weightedCoordinateQuadratic_le_lpNorm_sq") <;> assumption

#print axioms recovered_26

private theorem recovered_27 (t : ℝ) : |t| ^ (2 : ℝ) = t ^ (2 : ℕ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.abs_rpow_two_eq_sq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.abs_rpow_two_eq_sq") (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.abs_rpow_two_eq_sq") <;> assumption

#print axioms recovered_27

private theorem recovered_28 [Fact (1 ≤ ENNReal.ofReal p)]
    (hp_gt : 2 < p) (x : E) :
    (∑ i : Fin n, |x i| ^ p) ^ ((p - 2) / p) = ‖x‖ ^ (p - 2) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.coordinatePositivePowerFactor_eq_normFactor")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.coordinatePositivePowerFactor_eq_normFactor") (hp_gt := hp_gt) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.coordinatePositivePowerFactor_eq_normFactor") <;> assumption

#print axioms recovered_28

private theorem recovered_29 [Fact (1 ≤ ENNReal.ofReal p)]
    (hp_pos : 0 < p) (x : E) :
    (∑ i : Fin n, |x i| ^ p) ^ (2 / p) = ‖x‖ ^ (2 : ℕ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.sumAbsRpow_two_div_eq_norm_sq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.sumAbsRpow_two_div_eq_norm_sq") (hp_pos := hp_pos) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.sumAbsRpow_two_div_eq_norm_sq") <;> assumption

#print axioms recovered_29

private theorem recovered_30 [Fact (1 ≤ ENNReal.ofReal p)]
    (hp_gt : 2 < p) (ξ u v : E) :
    (∑ i : Fin n, |ξ i| ^ (p - 2) * u i * v i) ^ (2 : ℕ) ≤
      (∑ i : Fin n, |ξ i| ^ (p - 2) * u i ^ (2 : ℕ)) *
        (∑ i : Fin n, |ξ i| ^ (p - 2) * v i ^ (2 : ℕ)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.weightedCoordinateBilinear_sq_le")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.weightedCoordinateBilinear_sq_le") (hp_gt := hp_gt) (ξ := ξ) (u := u) (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.weightedCoordinateBilinear_sq_le") <;> assumption

#print axioms recovered_30

private theorem recovered_31 [Fact (1 ≤ ENNReal.ofReal p)]
    (hp_gt : 2 < p) {ξ : E} (hξ : ‖ξ‖ = 1) (s d : E) :
    |(p - 1) * (∑ i : Fin n, |ξ i| ^ (p - 2) * s i * d i) +
        (2 - p) * (∑ i : Fin n, |ξ i| ^ (p - 2) * ξ i * s i) *
          (∑ i : Fin n, |ξ i| ^ (p - 2) * ξ i * d i)| ≤
      (p - 1) * ‖s‖ * ‖d‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.weightedRankOnePerturbation_le")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.weightedRankOnePerturbation_le") (hp_gt := hp_gt) (ξ := ξ) (hξ := hξ) (s := s) (d := d)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.weightedRankOnePerturbation_le") <;> assumption

#print axioms recovered_31

private theorem recovered_32 [Fact (1 ≤ ENNReal.ofReal p)]
    (hp_gt : 2 < p) (x : E) (hx : x ≠ 0) :
    HasFDerivAt (halfSquaredLpNorm n p)
      (LinearMap.toContinuousLinearMap
        (lpPairingDual (ENNReal.ofReal p)
          (halfSquaredLpNormDualVector x))) x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_hasFDerivAt_nonzero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_hasFDerivAt_nonzero") (hp_gt := hp_gt) (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_hasFDerivAt_nonzero") <;> assumption

#print axioms recovered_32

private theorem recovered_33 [Fact (1 ≤ ENNReal.ofReal p)]
    (hp_gt : 2 < p) (x : E) :
    HasFDerivAt (halfSquaredLpNorm n p)
      (LinearMap.toContinuousLinearMap
        (lpPairingDual (ENNReal.ofReal p)
          (halfSquaredLpNormDualVector x))) x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_hasFDerivAt")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_hasFDerivAt") (hp_gt := hp_gt) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_hasFDerivAt") <;> assumption

#print axioms recovered_33

private theorem recovered_34
    [Fact (1 ≤ ENNReal.ofReal p)] (hp_gt : 2 < p) (z s : E) (hz : z ≠ 0) :
    dotProduct (WithLp.ofLp s) (halfSquaredLpNormDualVector z) =
      (∑ i : Fin n, |z i| ^ p) ^ (2 / p - 1) *
        ∑ i : Fin n, s i * (Real.sign (z i) * |z i| ^ (p - 1)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_pairing_eq_sumAbsPFactor")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_pairing_eq_sumAbsPFactor") (hp_gt := hp_gt) (z := z) (s := s) (hz := hz)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_pairing_eq_sumAbsPFactor") <;> assumption

#print axioms recovered_34

private def recovered_35
    [Fact (1 ≤ ENNReal.ofReal p)] (x y s : E) (t : ℝ) : ℝ :=
  let ξ : E := ‖AffineMap.lineMap x y t‖⁻¹ • AffineMap.lineMap x y t
  (p - 1) * (∑ i : Fin n, |ξ i| ^ (p - 2) * s i * (y - x) i) +
    (2 - p) * (∑ i : Fin n, |ξ i| ^ (p - 2) * ξ i * s i) *
      (∑ i : Fin n, |ξ i| ^ (p - 2) * ξ i * (y - x) i)

/-  Helper for Proposition 5.5: at a fixed nonzero point of the affine segment, the scalar
pairing with the duality vector has the normalized derivative predicted by the source Hessian
formula. -/

example : @recovered_35 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVectorPairingLineDerivExpr") := rfl
#print axioms recovered_35
abbrev halfSquaredLpNormDualVectorPairingLineDerivExpr := @recovered_35

private theorem recovered_36
    [Fact (1 ≤ ENNReal.ofReal p)] (hp_gt : 2 < p) (x y s : E) (t : ℝ)
    (hz : AffineMap.lineMap x y t ≠ 0) :
    HasDerivAt
      (fun u : ℝ ↦
        dotProduct (WithLp.ofLp s)
          (halfSquaredLpNormDualVector (AffineMap.lineMap x y u)))
      (halfSquaredLpNormDualVectorPairingLineDerivExpr (p := p) x y s t) t := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_pairing_hasDerivAt_line_nonzero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_pairing_hasDerivAt_line_nonzero") (hp_gt := hp_gt) (x := x) (y := y) (s := s) (t := t) (hz := hz)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_pairing_hasDerivAt_line_nonzero") <;> assumption

#print axioms recovered_36

private theorem recovered_37
    [Fact (1 ≤ ENNReal.ofReal p)] (hp_gt : 2 < p) (x y s : E) (t : ℝ)
    (hz : AffineMap.lineMap x y t ≠ 0) (hs : ‖s‖ ≤ 1) :
    |halfSquaredLpNormDualVectorPairingLineDerivExpr (p := p) x y s t| ≤
      (p - 1) * ‖y - x‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_pairingDeriv_bound_nonzero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_pairingDeriv_bound_nonzero") (hp_gt := hp_gt) (x := x) (y := y) (s := s) (t := t) (hz := hz) (hs := hs)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_pairingDeriv_bound_nonzero") <;> assumption

#print axioms recovered_37

private theorem recovered_38
    [Fact (1 ≤ ENNReal.ofReal p)] (hp_gt : 2 < p) (x y s : E)
    (hseg : (0 : E) ∉ segment ℝ x y) (hs : ‖s‖ ≤ 1) :
    |dotProduct (WithLp.ofLp s)
      (halfSquaredLpNormDualVector y - halfSquaredLpNormDualVector x)| ≤
      (p - 1) * ‖x - y‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_pairingBound_nonzeroSegment")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_pairingBound_nonzeroSegment") (hp_gt := hp_gt) (x := x) (y := y) (s := s) (hseg := hseg) (hs := hs)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNormDualVector_pairingBound_nonzeroSegment") <;> assumption

#print axioms recovered_38

private theorem recovered_39 [Fact (1 ≤ ENNReal.ofReal p)]
    (hp_gt : 2 < p) (x y : E) :
    ‖fderiv ℝ (halfSquaredLpNorm n p) x - fderiv ℝ (halfSquaredLpNorm n p) y‖ ≤
      (p - 1) * ‖x - y‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_fderiv_sub_opNorm_le")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_fderiv_sub_opNorm_le") (hp_gt := hp_gt) (x := x) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_fderiv_sub_opNorm_le") <;> assumption

#print axioms recovered_39

private theorem recovered_40 [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 ≤ p) :
    is_l_smooth_on (halfSquaredLpNorm n p) Set.univ (Real.toNNReal (p - 1)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_isLSmooth_internal")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_isLSmooth_internal") (hp := hp)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_5.0.halfSquaredLpNorm_isLSmooth_internal") <;> assumption

#print axioms recovered_40
namespace HalfSquaredLpNorm

/-  Canonical Chapter 5 owner theorem: for `p ≥ 2`, the half-squared `ℓ_p` norm on the canonical
`WithLp` model is globally `(p - 1)`-smooth. -/

theorem recovered_41 [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 ≤ p) :
    is_l_smooth_on (halfSquaredLpNorm n p) Set.univ (Real.toNNReal (p - 1)) := by
  first
  | exact _root_.HalfSquaredLpNorm.isLSmooth
  | exact _root_.HalfSquaredLpNorm.isLSmooth (hp := hp)
  | solve | apply _root_.HalfSquaredLpNorm.isLSmooth <;> assumption

#print axioms HalfSquaredLpNorm.recovered_41

theorem recovered_42 [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 ≤ p) (x y : E) :
    halfSquaredLpNorm n p y ≤
      halfSquaredLpNorm n p x
        + fderiv ℝ (halfSquaredLpNorm n p) x (y - x)
        + ((p - 1) / 2) * ‖x - y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.HalfSquaredLpNorm.upperModel
  | exact _root_.HalfSquaredLpNorm.upperModel (hp := hp) (x := x) (y := y)
  | solve | apply _root_.HalfSquaredLpNorm.upperModel <;> assumption

#print axioms HalfSquaredLpNorm.recovered_42

def recovered_43 (n : ℕ) (p : ℝ) (hp : 2 ≤ p) : Prop :=
  letI := factOneLeOfRealOfTwoLe hp
  is_l_smooth_on (halfSquaredLpNorm n p) Set.univ (Real.toNNReal (p - 1))

/-  Unfolding `HalfSquaredLpNorm.IsLSmooth` recovers the canonical owner statement with the
hidden `WithLp` side condition restored from `2 ≤ p`. -/

example : @HalfSquaredLpNorm.recovered_43 = @_root_.HalfSquaredLpNorm.IsLSmooth := rfl
#print axioms HalfSquaredLpNorm.recovered_43
abbrev IsLSmooth := @HalfSquaredLpNorm.recovered_43

@[simp] theorem recovered_44 (hp : 2 ≤ p) :
    IsLSmooth n p hp ↔
      letI := factOneLeOfRealOfTwoLe hp
      is_l_smooth_on (halfSquaredLpNorm n p) Set.univ (Real.toNNReal (p - 1)) := by
  first
  | exact _root_.HalfSquaredLpNorm.IsLSmooth_iff
  | exact _root_.HalfSquaredLpNorm.IsLSmooth_iff (hp := hp)
  | solve | apply _root_.HalfSquaredLpNorm.IsLSmooth_iff <;> assumption

#print axioms HalfSquaredLpNorm.recovered_44

theorem IsLSmooth.recovered_45 {hp : 2 ≤ p} (h : IsLSmooth n p hp) :
    letI := factOneLeOfRealOfTwoLe hp
    is_l_smooth_on (halfSquaredLpNorm n p) Set.univ (Real.toNNReal (p - 1)) := by
  first
  | exact _root_.HalfSquaredLpNorm.IsLSmooth.apply
  | exact _root_.HalfSquaredLpNorm.IsLSmooth.apply (hp := hp) (h := h)
  | solve | apply _root_.HalfSquaredLpNorm.IsLSmooth.apply <;> assumption

#print axioms HalfSquaredLpNorm.IsLSmooth.recovered_45

def recovered_46 (n : ℕ) (p : ℝ) (hp : 2 ≤ p)
    (x y : WithLp (ENNReal.ofReal p) (Fin n → ℝ)) : Prop :=
  letI := factOneLeOfRealOfTwoLe hp
  halfSquaredLpNorm n p y ≤
    halfSquaredLpNorm n p x
      + fderiv ℝ (halfSquaredLpNorm n p) x (y - x)
      + ((p - 1) / 2) * ‖x - y‖ ^ (2 : ℕ)

/-  Unfolding `HalfSquaredLpNorm.SatisfiesUpperModel` recovers the displayed quadratic upper-model
inequality with the hidden `WithLp` side condition restored from `2 ≤ p`. -/

example : @HalfSquaredLpNorm.recovered_46 = @_root_.HalfSquaredLpNorm.SatisfiesUpperModel := rfl
#print axioms HalfSquaredLpNorm.recovered_46
abbrev SatisfiesUpperModel := @HalfSquaredLpNorm.recovered_46

@[simp] theorem recovered_47 (hp : 2 ≤ p) (x y : E) :
    SatisfiesUpperModel n p hp x y ↔
      letI := factOneLeOfRealOfTwoLe hp
      halfSquaredLpNorm n p y ≤
        halfSquaredLpNorm n p x
          + fderiv ℝ (halfSquaredLpNorm n p) x (y - x)
          + ((p - 1) / 2) * ‖x - y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.HalfSquaredLpNorm.SatisfiesUpperModel_iff
  | exact _root_.HalfSquaredLpNorm.SatisfiesUpperModel_iff (hp := hp) (x := x) (y := y)
  | solve | apply _root_.HalfSquaredLpNorm.SatisfiesUpperModel_iff <;> assumption

#print axioms HalfSquaredLpNorm.recovered_47

theorem SatisfiesUpperModel.recovered_48 {hp : 2 ≤ p} {x y : E}
    (h : SatisfiesUpperModel n p hp x y) :
    letI := factOneLeOfRealOfTwoLe hp
    halfSquaredLpNorm n p y ≤
      halfSquaredLpNorm n p x
        + fderiv ℝ (halfSquaredLpNorm n p) x (y - x)
        + ((p - 1) / 2) * ‖x - y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.HalfSquaredLpNorm.SatisfiesUpperModel.apply
  | exact _root_.HalfSquaredLpNorm.SatisfiesUpperModel.apply (hp := hp) (x := x) (y := y) (h := h)
  | solve | apply _root_.HalfSquaredLpNorm.SatisfiesUpperModel.apply <;> assumption

#print axioms HalfSquaredLpNorm.SatisfiesUpperModel.recovered_48
end HalfSquaredLpNorm

/- Proposition 5.5 is `source-facing`: the textbook object is the half-squared `ℓ_p` norm on
`ℝ^n`. Domain sampling identifies the ambient owner object as the canonical `WithLp` model and
the chapter owner property as `is_l_smooth_on`; the quadratic upper model is a companion
`bridge/view` consequence of that owner-level smoothness statement. The file names the source
function itself as `halfSquaredLpNorm`, keeps the canonical owner theorems under
`HalfSquaredLpNorm`, and exposes source-facing wrappers `HalfSquaredLpNorm.IsLSmooth` and
`HalfSquaredLpNorm.SatisfiesUpperModel` so the public label theorems do not need theorem-local
`letI` scaffolding. -/

-- Proof sketch: prove first that `x ↦ ‖x‖² / 2` on `E` is differentiable for `p ≥ 2`, compute
-- its Fréchet derivative in the canonical `WithLp` normed-space model, and then bound the
-- derivative difference by `p - 1` using the coordinate estimates from the textbook proof
-- together with Hölder/Cauchy-Schwarz.
/-  Proposition 5.5: for `p ≥ 2`, the half-squared `ℓ_p` norm on `ℝ^n`, viewed on the canonical
`WithLp` model, is globally `(p - 1)`-smooth with respect to the `ℓ_p` norm. This is the
owner-level Chapter 5 formulation of the textbook statement. -/

theorem recovered_49 (hp : 2 ≤ p) :
    HalfSquaredLpNorm.IsLSmooth n p hp := by
  first
  | exact _root_.half_squared_lp_norm_is_l_smooth
  | exact _root_.half_squared_lp_norm_is_l_smooth (hp := hp)
  | solve | apply _root_.half_squared_lp_norm_is_l_smooth <;> assumption

#print axioms recovered_49

theorem recovered_50 (hp : 2 ≤ p) (x y : E) :
    HalfSquaredLpNorm.SatisfiesUpperModel n p hp x y := by
  first
  | exact _root_.half_squared_lp_norm_upper_model
  | exact _root_.half_squared_lp_norm_upper_model (hp := hp) (x := x) (y := y)
  | solve | apply _root_.half_squared_lp_norm_upper_model <;> assumption

#print axioms recovered_50
end


end


end Recovery_F_f07c01f4187be8fb4f7ca81e
