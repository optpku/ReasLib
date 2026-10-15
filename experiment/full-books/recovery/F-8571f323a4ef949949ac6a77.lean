import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap01.section05
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8571f323a4ef949949ac6a77

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



open Filter
open scoped BigOperators

section Chap01
section Section05

/-  The partial sum `D n` of the decimal expansion determined by `digits`. -/

noncomputable def recovered_0 (digits : ℕ → Fin 10) (n : ℕ) : ℝ :=
  (Finset.range n).sum fun i => (digits (i + 1) : ℝ) / (10 : ℝ) ^ (i + 1)

/-  The decimal digits `digits` approximate `x` with the bounds `D n ≤ x ≤ D n + 1/10^n`. -/

example : @recovered_0 = @_root_.decimalPrefix := rfl
#print axioms recovered_0

def recovered_1 (digits : ℕ → Fin 10) (x : ℝ) : Prop :=
  ∀ n : ℕ, decimalPrefix digits n ≤ x ∧ x ≤ decimalPrefix digits n + 1 / (10 : ℝ) ^ n

/-  The decimal digits `digits` approximate `x` with strict lower bounds `D n < x`
and start with a leading `0` digit. -/

example : @recovered_1 = @_root_.decimalBounds := rfl
#print axioms recovered_1

def recovered_2 (digits : ℕ → Fin 10) (x : ℝ) : Prop :=
  digits 0 = 0 ∧
    ∀ n : ℕ, decimalPrefix digits n < x ∧ x ≤ decimalPrefix digits n + 1 / (10 : ℝ) ^ n

/-  Expanding one more digit in the decimal prefix. -/

example : @recovered_2 = @_root_.decimalBoundsStrict := rfl
#print axioms recovered_2

lemma recovered_3 (digits : ℕ → Fin 10) (n : ℕ) :
    decimalPrefix digits (n + 1) =
      decimalPrefix digits n + (digits (n + 1) : ℝ) / (10 : ℝ) ^ (n + 1) := by
  first
  | exact _root_.decimalPrefix_succ
  | solve | apply _root_.decimalPrefix_succ <;> assumption

#print axioms recovered_3

lemma recovered_4 (digits : ℕ → Fin 10) (n : ℕ) :
    0 ≤ decimalPrefix digits n := by
  first
  | exact _root_.decimalPrefix_nonneg
  | solve | apply _root_.decimalPrefix_nonneg <;> assumption

#print axioms recovered_4

lemma recovered_5 (digits : ℕ → Fin 10) (n : ℕ) :
    decimalPrefix digits n ≤ decimalPrefix digits (n + 1) := by
  first
  | exact _root_.decimalPrefix_le_succ
  | solve | apply _root_.decimalPrefix_le_succ <;> assumption

#print axioms recovered_5

lemma recovered_6 (digits : ℕ → Fin 10) :
    Monotone (decimalPrefix digits) := by
  first
  | exact _root_.decimalPrefix_monotone
  | solve | apply _root_.decimalPrefix_monotone <;> assumption

#print axioms recovered_6

lemma recovered_7 (digits : ℕ → Fin 10) (n k : ℕ) :
    decimalPrefix digits (n + k) ≤ decimalPrefix digits n + 1 / (10 : ℝ) ^ n := by
  first
  | exact _root_.decimalPrefix_tail_le
  | solve | apply _root_.decimalPrefix_tail_le <;> assumption

#print axioms recovered_7

lemma recovered_8 (digits : ℕ → Fin 10) (n : ℕ) :
    decimalPrefix digits n ≤ 1 := by
  first
  | exact _root_.decimalPrefix_le_one
  | solve | apply _root_.decimalPrefix_le_one <;> assumption

#print axioms recovered_8

lemma recovered_9 (digits : ℕ → Fin 10) (n m : ℕ) :
    decimalPrefix digits m ≤ decimalPrefix digits n + 1 / (10 : ℝ) ^ n := by
  first
  | exact _root_.decimalPrefix_le_prefix_add
  | solve | apply _root_.decimalPrefix_le_prefix_add <;> assumption

#print axioms recovered_9

lemma recovered_10 {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 / (10 : ℝ) ^ n < ε := by
  first
  | exact _root_.one_div_pow_ten_lt
  | solve | apply _root_.one_div_pow_ten_lt <;> assumption

#print axioms recovered_10

lemma recovered_11 (digits : ℕ → Fin 10) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, decimalBounds digits x := by
  first
  | exact _root_.exists_sup_decimalBounds
  | solve | apply _root_.exists_sup_decimalBounds <;> assumption

#print axioms recovered_11

lemma recovered_12 (digits : ℕ → Fin 10) {x y : ℝ}
    (hx : decimalBounds digits x) (hy : decimalBounds digits y) : x = y := by
  first
  | exact _root_.decimalBounds_value_unique
  | solve | apply _root_.decimalBounds_value_unique <;> assumption

#print axioms recovered_12

lemma recovered_13 {digits : ℕ → Fin 10} {x : ℝ}
    (hzero : digits 0 = 0) (hpos : ∀ n, 0 < (digits (n + 1) : ℝ))
    (h : decimalBounds digits x) : decimalBoundsStrict digits x := by
  first
  | exact _root_.decimalBounds_strict_of_pos_digits
  | solve | apply _root_.decimalBounds_strict_of_pos_digits <;> assumption

#print axioms recovered_13

lemma recovered_14 (digits : ℕ → Fin 10)
    (hzero : digits 0 = 0) (hpos : ∀ n, 0 < (digits (n + 1) : ℝ)) :
    ∃! y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 ∧ decimalBoundsStrict digits y := by
  first
  | exact _root_.diagonal_digits_value
  | solve | apply _root_.diagonal_digits_value <;> assumption

#print axioms recovered_14

lemma recovered_15 {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ digits : ℕ → Fin 10, decimalBoundsStrict digits x := by
  first
  | exact _root_.exists_digits_decimalBoundsStrict
  | solve | apply _root_.exists_digits_decimalBoundsStrict <;> assumption

#print axioms recovered_15

lemma recovered_16 {x : ℝ} {digits₁ digits₂ : ℕ → Fin 10}
    (h₁ : decimalBoundsStrict digits₁ x) (h₂ : decimalBoundsStrict digits₂ x) :
    digits₁ = digits₂ := by
  first
  | exact _root_.decimalBoundsStrict_digits_unique
  | solve | apply _root_.decimalBoundsStrict_digits_unique <;> assumption

#print axioms recovered_16

theorem recovered_17 :
    (∀ digits : ℕ → Fin 10, ∃! x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ decimalBounds digits x) ∧
      ∀ x : ℝ, x ∈ Set.Ioc (0 : ℝ) 1 →
        (∃ digits : ℕ → Fin 10, decimalBounds digits x) ∧
          ∃! digits : ℕ → Fin 10, decimalBoundsStrict digits x := by
  first
  | exact _root_.decimal_expansion_properties
  | solve | apply _root_.decimal_expansion_properties <;> assumption

#print axioms recovered_17

lemma recovered_18 (f : ℕ → Set.Ioc (0 : ℝ) 1) :
    ∃ y ∈ Set.Ioc (0 : ℝ) 1, ∀ n : ℕ, y ≠ (f n : ℝ) := by
  first
  | exact _root_.diagonal_not_in_enumeration
  | solve | apply _root_.diagonal_not_in_enumeration <;> assumption

#print axioms recovered_18

theorem recovered_19 :
    ¬ Set.Countable (Set.Ioc (0 : ℝ) 1) := by
  first
  | exact _root_.cantor_uncountable_Ioc
  | solve | apply _root_.cantor_uncountable_Ioc <;> assumption

#print axioms recovered_19

theorem recovered_20
    (x : ℚ) (digits : ℕ → Fin 10) (_hx : (x : ℝ) ∈ Set.Ioc (0 : ℝ) 1)
    (hx_digits : decimalBounds digits (x : ℝ)) :
    ∃ N P : ℕ, 0 < N ∧ 0 < P ∧ ∀ {n}, N ≤ n → digits n = digits (n + P) := by
  first
  | exact _root_.rational_decimal_digits_eventually_periodic
  | solve | apply _root_.rational_decimal_digits_eventually_periodic <;> assumption

#print axioms recovered_20

def Nat.recovered_21 : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.triangle n + (n + 1)


example : @Nat.recovered_21 = @_root_.Nat.triangle := by
  funext n
  cases n <;> rfl
#print axioms Nat.recovered_21

@[simp] lemma Nat.recovered_22 : Nat.triangle 0 = 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap01.section05.0.Nat.triangle_zero")
  | solve | apply (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap01.section05.0.Nat.triangle_zero") <;> assumption

#print axioms Nat.recovered_22

lemma Nat.recovered_23 (n : ℕ) :
    Nat.triangle (n + 1) = Nat.triangle n + (n + 1) := by
  first
  | exact (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap01.section05.0.Nat.triangle_succ'")
  | solve | apply (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap01.section05.0.Nat.triangle_succ'") <;> assumption

#print axioms Nat.recovered_23

noncomputable def recovered_24 : ℕ → Fin 10 :=
  fun n => by
    classical
    exact if ∃ k, n = Nat.triangle (k + 1) then (1 : Fin 10) else 0


example : @recovered_24 = @_root_.digitsInc := rfl
#print axioms recovered_24

lemma recovered_25 (k : ℕ) : digitsInc (Nat.triangle (k + 1)) = 1 := by
  first
  | exact _root_.digitsInc_triangle
  | solve | apply _root_.digitsInc_triangle <;> assumption

#print axioms recovered_25

lemma recovered_26 {n : ℕ} (h : ¬ ∃ k, n = Nat.triangle (k + 1)) :
    digitsInc n = 0 := by
  first
  | exact _root_.digitsInc_zero
  | solve | apply _root_.digitsInc_zero <;> assumption

#print axioms recovered_26

lemma recovered_27 (n : ℕ) : (digitsInc n : ℝ) ≤ 1 := by
  first
  | exact _root_.digitsInc_le_one
  | solve | apply _root_.digitsInc_le_one <;> assumption

#print axioms recovered_27

lemma recovered_28 : StrictMono Nat.triangle := by
  first
  | exact _root_.triangle_strictMono
  | solve | apply _root_.triangle_strictMono <;> assumption

#print axioms recovered_28

lemma recovered_29 (k : ℕ) : k ≤ Nat.triangle (k + 1) := by
  first
  | exact _root_.le_triangle_succ
  | solve | apply _root_.le_triangle_succ <;> assumption

#print axioms recovered_29

lemma recovered_30 :
    ∀ N P, 0 < P → ∃ n ≥ N, digitsInc n = 1 ∧ digitsInc (n + P) = 0 := by
  first
  | exact _root_.digitsInc_nonperiodic_gap
  | solve | apply _root_.digitsInc_nonperiodic_gap <;> assumption

#print axioms recovered_30

noncomputable def recovered_31 : ℝ :=
  ∑' n : ℕ, (digitsInc (n + 1) : ℝ) / (10 : ℝ) ^ (n + 1)


example : @recovered_31 = @_root_.decimalWithIncreasingZeroBlocks := rfl
#print axioms recovered_31

lemma recovered_32 :
    decimalBoundsStrict digitsInc decimalWithIncreasingZeroBlocks := by
  first
  | exact _root_.decimalWithIncreasingZeroBlocks_bounds
  | solve | apply _root_.decimalWithIncreasingZeroBlocks_bounds <;> assumption

#print axioms recovered_32

theorem recovered_33 :
    Irrational decimalWithIncreasingZeroBlocks := by
  first
  | exact _root_.irrational_decimalWithIncreasingZeroBlocks
  | solve | apply _root_.irrational_decimalWithIncreasingZeroBlocks <;> assumption

#print axioms recovered_33
end Section05
end Chap01



end Recovery_F_8571f323a4ef949949ac6a77
