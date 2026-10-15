import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap05.section04
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_15b2540444c9fe2a243d9d86



section Chap05
section Section04

open Set Filter

/-  Proposition 5.4.1. There exists a unique function `L : (0,∞) → ℝ` such that
`(i)` `L 1 = 0`; `(ii)` `L` is differentiable with derivative `1/x`; `(iii)`
`L` is strictly increasing, bijective, and `L x → -∞` as `x → 0⁺` while
`L x → ∞` as `x → ∞`; `(iv)` `L (x*y) = L x + L y` for `x,y > 0`; `(v)` for
rational `q` and `x > 0`, `L (x^q) = q * L x`. -/

def recovered_0 (L : ℝ → ℝ) : Prop :=
  L 1 = 0 ∧
    (∀ x > 0, HasDerivAt L (1 / x) x) ∧
    StrictMonoOn L (Set.Ioi 0) ∧
    Function.Surjective (fun x : Set.Ioi (0 : ℝ) => L x) ∧
    Tendsto L (nhdsWithin 0 (Set.Ioi 0)) atBot ∧
    Tendsto L atTop atTop ∧
    (∀ {x y}, 0 < x → 0 < y → L (x * y) = L x + L y) ∧
    (∀ {q : ℚ} {x}, 0 < x → L (Real.rpow x q) = (q : ℝ) * L x)

/-  `\log` from mathlib satisfies the axioms characterizing the logarithm. -/

example : @recovered_0 = @_root_.LogAxioms := rfl
#print axioms recovered_0

lemma recovered_1 : LogAxioms Real.log := by
  first
  | exact _root_.log_satisfies_LogAxioms
  | solve | apply _root_.log_satisfies_LogAxioms <;> assumption

#print axioms recovered_1

lemma recovered_2 {L : ℝ → ℝ} (hL : LogAxioms L) {x : ℝ} (hx : 0 < x) :
    L x = Real.log x := by
  first
  | exact _root_.logAxioms_eq_log_on_pos
  | solve | apply _root_.logAxioms_eq_log_on_pos <;> assumption

#print axioms recovered_2

lemma recovered_3 {L₁ L₂ : ℝ → ℝ} (hL₁ : LogAxioms L₁) (hL₂ : LogAxioms L₂)
    {x : ℝ} (hx : 0 < x) : L₁ x = L₂ x := by
  first
  | exact _root_.logAxioms_unique_on_pos
  | solve | apply _root_.logAxioms_unique_on_pos <;> assumption

#print axioms recovered_3

theorem recovered_4 :
    ∃ L : ℝ → ℝ, LogAxioms L ∧ ∀ L', LogAxioms L' → ∀ {x}, 0 < x → L' x = L x := by
  first
  | exact _root_.exists_unique_log_function
  | solve | apply _root_.exists_unique_log_function <;> assumption

#print axioms recovered_4

def recovered_5 (E : ℝ → ℝ) : Prop :=
  E 0 = 1 ∧
    (∀ x, HasDerivAt E (E x) x) ∧
    StrictMono E ∧
    (∀ y, 0 < y → ∃ x, E x = y) ∧
    Tendsto E atBot (nhds 0) ∧
    Tendsto E atTop atTop ∧
    (∀ x y, E (x + y) = E x * E y) ∧
    (∀ (q : ℚ) (x : ℝ), E (q * x) = Real.rpow (E x) q)

/-  `Real.exp` satisfies the axioms characterizing the exponential. -/

example : @recovered_5 = @_root_.ExpAxioms := rfl
#print axioms recovered_5

lemma recovered_6 : ExpAxioms Real.exp := by
  first
  | exact _root_.exp_satisfies_ExpAxioms
  | solve | apply _root_.exp_satisfies_ExpAxioms <;> assumption

#print axioms recovered_6

theorem recovered_7 : ∃! E : ℝ → ℝ, ExpAxioms E := by
  first
  | exact _root_.exists_unique_exp_function
  | solve | apply _root_.exists_unique_exp_function <;> assumption

#print axioms recovered_7

lemma recovered_8 (x y : ℝ) : Real.exp (x * y) = (Real.exp x) ^ y := by
  first
  | exact _root_.exp_mul_rpow
  | solve | apply _root_.exp_mul_rpow <;> assumption

#print axioms recovered_8

lemma recovered_9 (x y : ℝ) (hx : 0 < x) : Real.log (x ^ y) = y * Real.log x := by
  first
  | exact _root_.log_rpow_pos
  | solve | apply _root_.log_rpow_pos <;> assumption

#print axioms recovered_9
end Section04
end Chap05



end Recovery_F_15b2540444c9fe2a243d9d86
