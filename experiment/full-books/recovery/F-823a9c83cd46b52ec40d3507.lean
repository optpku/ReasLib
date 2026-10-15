import Lean
import Mathlib
import Analysis2_Tao_2022.Chap05.section01
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_823a9c83cd46b52ec40d3507



section Chap05
section Section01

/-  Definition 5.1.1: Let L > 0. A function f : ℝ → ℂ is periodic with period L
if for every x : ℝ, one has f (x + L) = f x. -/

def recovered_0 (L : ℝ) (f : ℝ → ℂ) : Prop :=
  0 < L ∧ Function.Periodic f L

/-  Definition 5.1.2 (ℤ-periodic and Lℤ-periodic):
A function `f : ℝ → ℂ` is ℤ-periodic iff it is `1`-periodic, i.e.
`f (x + 1) = f x` for all `x : ℝ`. -/

example : @recovered_0 = @_root_.IsPeriodicWithPeriod := rfl
#print axioms recovered_0

def recovered_1 (f : ℝ → ℂ) : Prop :=
  Function.Periodic f 1

/-  A function is Lℤ-periodic when it is periodic with positive period `L`. -/

example : @recovered_1 = @_root_.IsZPeriodic := rfl
#print axioms recovered_1

abbrev recovered_2 (L : ℝ) (f : ℝ → ℂ) : Prop :=
  IsPeriodicWithPeriod L f

/-  Definition 5.1.3 (Integer part and fractional part): for `x : ℝ`, `[x]` is the unique
integer `k : ℤ` such that `k ≤ x < k + 1`. -/

example : @recovered_2 = @_root_.IsLZPeriodic := rfl
#print axioms recovered_2

noncomputable def recovered_3 (x : ℝ) : ℤ :=
  Int.floor x

/-  The fractional part of `x : ℝ`, defined by `{x} = x - [x]`. -/

example : @recovered_3 = @_root_.integerPart := rfl
#print axioms recovered_3

noncomputable def recovered_4 (x : ℝ) : ℝ :=
  x - (integerPart x : ℝ)

/-  Helper for Example 5.1.2: periodicity is preserved when viewing a real-valued periodic function
as complex-valued via coercion. -/

example : @recovered_4 = @_root_.fractionalPart := rfl
#print axioms recovered_4

lemma recovered_5
    {g : ℝ → ℝ} {T : ℝ} (hg : Function.Periodic g T) :
    Function.Periodic (fun x : ℝ => (g x : ℂ)) T := by
  exact hg.comp (fun x : ℝ => (x : ℂ))

#print axioms recovered_5

lemma recovered_6 :
    Function.Periodic (fun x : ℝ => (Real.sin x : ℂ)) (2 * Real.pi) ∧
    Function.Periodic (fun x : ℝ => (Real.cos x : ℂ)) (2 * Real.pi) ∧
    Function.Periodic (fun x : ℝ => Complex.exp (x * Complex.I)) (2 * Real.pi) := by
  first
  | exact _root_.helperForExample_5_1_2_base_periodic_trig_exp
  | solve | apply _root_.helperForExample_5_1_2_base_periodic_trig_exp <;> assumption

#print axioms recovered_6

lemma recovered_7
    {f : ℝ → ℂ} {L : ℝ} (hf : Function.Periodic f L) :
    ∀ k : ℤ, Function.Periodic f (L * (k : ℝ)) := by
  first
  | exact _root_.helperForExample_5_1_2_periodic_mul_int_right
  | solve | apply _root_.helperForExample_5_1_2_periodic_mul_int_right <;> assumption

#print axioms recovered_7

lemma recovered_8 :
    ¬ ∃ L : ℝ, IsPeriodicWithPeriod L (fun x : ℝ => (x : ℂ)) := by
  first
  | exact _root_.helperForExample_5_1_2_identity_not_periodic_with_positive_period
  | solve | apply _root_.helperForExample_5_1_2_identity_not_periodic_with_positive_period <;> assumption

#print axioms recovered_8

lemma recovered_9
    (L : ℝ) (hL : 0 < L) : IsPeriodicWithPeriod L (fun _ : ℝ => (1 : ℂ)) := by
  first
  | exact _root_.helperForExample_5_1_2_constant_one_isPeriodicWithPeriod
  | solve | apply _root_.helperForExample_5_1_2_constant_one_isPeriodicWithPeriod <;> assumption

#print axioms recovered_9

theorem recovered_10 :
    IsPeriodicWithPeriod (2 * Real.pi) (fun x : ℝ => (Real.sin x : ℂ)) ∧
    IsPeriodicWithPeriod (2 * Real.pi) (fun x : ℝ => (Real.cos x : ℂ)) ∧
    IsPeriodicWithPeriod (2 * Real.pi) (fun x : ℝ => Complex.exp (x * Complex.I)) ∧
    (∀ k : ℤ, Function.Periodic (fun x : ℝ => (Real.sin x : ℂ)) ((2 * Real.pi) * (k : ℝ))) ∧
    (∀ k : ℤ, Function.Periodic (fun x : ℝ => (Real.cos x : ℂ)) ((2 * Real.pi) * (k : ℝ))) ∧
    (∀ k : ℤ, Function.Periodic (fun x : ℝ => Complex.exp (x * Complex.I)) ((2 * Real.pi) * (k : ℝ))) ∧
    (¬ ∃ L : ℝ, IsPeriodicWithPeriod L (fun x : ℝ => (x : ℂ))) ∧
    (∀ L : ℝ, 0 < L → IsPeriodicWithPeriod L (fun _ : ℝ => (1 : ℂ))) := by
  first
  | exact _root_.periodicity_examples_basic
  | solve | apply _root_.periodicity_examples_basic <;> assumption

#print axioms recovered_10

lemma recovered_11
    {L : ℝ} {f : ℝ → ℂ} (hLper : Function.Periodic f L) :
    ∀ x : ℝ, ∀ k : ℤ, f (x + (k : ℝ) * L) = f x := by
  first
  | exact _root_.helperForCorollary_5_1_1_intShift_ofPeriodic
  | solve | apply _root_.helperForCorollary_5_1_1_intShift_ofPeriodic <;> assumption

#print axioms recovered_11

lemma recovered_12
    {L : ℝ} {f : ℝ → ℂ} (hIsPer : IsPeriodicWithPeriod L f) :
    ∀ x : ℝ, ∀ k : ℤ, f (x + (k : ℝ) * L) = f x := by
  first
  | exact _root_.helperForCorollary_5_1_1_intShift_ofIsPeriodicWithPeriod
  | solve | apply _root_.helperForCorollary_5_1_1_intShift_ofIsPeriodicWithPeriod <;> assumption

#print axioms recovered_12

lemma recovered_13
    {f : ℝ → ℂ} (hIsPer1 : IsPeriodicWithPeriod 1 f) :
    ∀ x : ℝ, ∀ k : ℤ, f (x + (k : ℝ)) = f x := by
  first
  | exact _root_.helperForCorollary_5_1_1_unitPeriodSpecialization
  | solve | apply _root_.helperForCorollary_5_1_1_unitPeriodSpecialization <;> assumption

#print axioms recovered_13

theorem recovered_14 :
    (∀ {L : ℝ} {f : ℝ → ℂ}, IsPeriodicWithPeriod L f →
      ∀ x : ℝ, ∀ k : ℤ, f (x + (k : ℝ) * L) = f x) ∧
    (∀ {f : ℝ → ℂ}, IsPeriodicWithPeriod 1 f →
      ∀ x : ℝ, ∀ k : ℤ, f (x + (k : ℝ)) = f x) := by
  first
  | exact _root_.periodic_integer_shift_invariance
  | solve | apply _root_.periodic_integer_shift_invariance <;> assumption

#print axioms recovered_14

noncomputable def recovered_15 : ℝ → ℂ :=
  fun x => if x - (Int.floor x : ℝ) < (1 / 2 : ℝ) then (1 : ℂ) else 0

/-  Example 5.1.4: For `n : ℤ`, the functions `x ↦ cos(2πnx)`, `x ↦ sin(2πnx)`, and
`x ↦ exp(2πinx)` are all `ℤ`-periodic (equivalently `1`-periodic). Another `ℤ`-periodic
function is the square wave. -/

example : @recovered_15 = @_root_.squareWave := rfl
#print axioms recovered_15

theorem recovered_16 (n : ℤ) :
    IsZPeriodic (fun x : ℝ => (Real.cos (2 * Real.pi * (n : ℝ) * x) : ℂ)) ∧
    IsZPeriodic (fun x : ℝ => (Real.sin (2 * Real.pi * (n : ℝ) * x) : ℂ)) ∧
    IsZPeriodic (fun x : ℝ => Complex.exp (2 * Real.pi * (n : ℝ) * x * Complex.I)) ∧
    IsZPeriodic squareWave := by
  first
  | exact _root_.zPeriodic_trig_modes_and_squareWave
  | solve | apply _root_.zPeriodic_trig_modes_and_squareWave <;> assumption

#print axioms recovered_16

lemma recovered_17
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_per : IsZPeriodic f) :
    Bornology.IsBounded (Set.range f) := by
  first
  | exact _root_.helperForLemma_5_1_5a_boundedRange_of_continuous_periodic
  | solve | apply _root_.helperForLemma_5_1_5a_boundedRange_of_continuous_periodic <;> assumption

#print axioms recovered_17

lemma recovered_18
    {f : ℝ → ℂ} (hbounded : Bornology.IsBounded (Set.range f)) :
    ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C := by
  first
  | exact _root_.helperForLemma_5_1_5a_exists_uniform_norm_bound_of_boundedRange
  | solve | apply _root_.helperForLemma_5_1_5a_exists_uniform_norm_bound_of_boundedRange <;> assumption

#print axioms recovered_18

lemma recovered_19
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_per : IsZPeriodic f) :
    ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C := by
  first
  | exact _root_.isZPeriodic_continuous_bounded
  | solve | apply _root_.isZPeriodic_continuous_bounded <;> assumption

#print axioms recovered_19

lemma recovered_20
    {f g : ℝ → ℂ} (hf : Continuous f ∧ IsZPeriodic f) (hg : Continuous g ∧ IsZPeriodic g) :
    Continuous (f + g) ∧ IsZPeriodic (f + g) := by
  first
  | exact _root_.helperForLemma_5_1_5b_add_closed
  | solve | apply _root_.helperForLemma_5_1_5b_add_closed <;> assumption

#print axioms recovered_20

lemma recovered_21
    {f g : ℝ → ℂ} (hf : Continuous f ∧ IsZPeriodic f) (hg : Continuous g ∧ IsZPeriodic g) :
    Continuous (f - g) ∧ IsZPeriodic (f - g) := by
  first
  | exact _root_.helperForLemma_5_1_5b_sub_closed
  | solve | apply _root_.helperForLemma_5_1_5b_sub_closed <;> assumption

#print axioms recovered_21

lemma recovered_22
    {f g : ℝ → ℂ} (hf : Continuous f ∧ IsZPeriodic f) (hg : Continuous g ∧ IsZPeriodic g) :
    Continuous (f * g) ∧ IsZPeriodic (f * g) := by
  first
  | exact _root_.helperForLemma_5_1_5b_mul_closed
  | solve | apply _root_.helperForLemma_5_1_5b_mul_closed <;> assumption

#print axioms recovered_22

lemma recovered_23
    {f : ℝ → ℂ} (c : ℂ) (hf : Continuous f ∧ IsZPeriodic f) :
    Continuous (c • f) ∧ IsZPeriodic (c • f) := by
  first
  | exact _root_.helperForLemma_5_1_5b_smul_closed
  | solve | apply _root_.helperForLemma_5_1_5b_smul_closed <;> assumption

#print axioms recovered_23

lemma recovered_24
    {f g : ℝ → ℂ} (hf : Continuous f ∧ IsZPeriodic f) (hg : Continuous g ∧ IsZPeriodic g)
    (c : ℂ) :
    (Continuous (f + g) ∧ IsZPeriodic (f + g)) ∧
    (Continuous (f - g) ∧ IsZPeriodic (f - g)) ∧
    (Continuous (f * g) ∧ IsZPeriodic (f * g)) ∧
    (Continuous (c • f) ∧ IsZPeriodic (c • f)) := by
  first
  | exact _root_.isZPeriodic_continuous_add_sub_mul_smul
  | solve | apply _root_.isZPeriodic_continuous_add_sub_mul_smul <;> assumption

#print axioms recovered_24

lemma recovered_25
    {f : ℝ → ℂ} {u : ℕ → ℝ → ℂ}
    (hlim : TendstoUniformly u f Filter.atTop)
    (hcont : ∀ n : ℕ, Continuous (u n)) :
    Continuous f := by
  first
  | exact _root_.helperForLemma_5_1_5c_continuous_of_uniform_limit
  | solve | apply _root_.helperForLemma_5_1_5c_continuous_of_uniform_limit <;> assumption

#print axioms recovered_25

lemma recovered_26
    {u : ℕ → ℝ → ℂ}
    (hper : ∀ n : ℕ, IsZPeriodic (u n))
    (x : ℝ) :
    (fun n : ℕ => u n (x + 1)) =ᶠ[Filter.atTop] (fun n : ℕ => u n x) := by
  first
  | exact _root_.helperForLemma_5_1_5c_eventuallyEq_shifted_sequence
  | solve | apply _root_.helperForLemma_5_1_5c_eventuallyEq_shifted_sequence <;> assumption

#print axioms recovered_26

lemma recovered_27
    {f : ℝ → ℂ} {u : ℕ → ℝ → ℂ}
    (hlim : TendstoUniformly u f Filter.atTop)
    (hper : ∀ n : ℕ, IsZPeriodic (u n))
    (x : ℝ) :
    f (x + 1) = f x := by
  first
  | exact _root_.helperForLemma_5_1_5c_shift_eq_of_uniform_limit
  | solve | apply _root_.helperForLemma_5_1_5c_shift_eq_of_uniform_limit <;> assumption

#print axioms recovered_27

lemma recovered_28
    {f : ℝ → ℂ} {u : ℕ → ℝ → ℂ}
    (hlim : TendstoUniformly u f Filter.atTop)
    (hper : ∀ n : ℕ, IsZPeriodic (u n)) :
    IsZPeriodic f := by
  first
  | exact _root_.helperForLemma_5_1_5c_isZPeriodic_of_uniform_limit
  | solve | apply _root_.helperForLemma_5_1_5c_isZPeriodic_of_uniform_limit <;> assumption

#print axioms recovered_28

lemma recovered_29
    {f : ℝ → ℂ} {u : ℕ → ℝ → ℂ}
    (hcont : ∀ n : ℕ, Continuous (u n))
    (hper : ∀ n : ℕ, IsZPeriodic (u n))
    (hlim : TendstoUniformly u f Filter.atTop) :
    Continuous f ∧ IsZPeriodic f := by
  first
  | exact _root_.isZPeriodic_continuous_of_tendstoUniformly
  | solve | apply _root_.isZPeriodic_continuous_of_tendstoUniformly <;> assumption

#print axioms recovered_29
end Section01
end Chap05



end Recovery_F_823a9c83cd46b52ec40d3507
