import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap03.section03
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_509ffac913c5fbd0c0590543



open scoped Topology

section Chap03
section Section03

/-  Lemma 3.3.1. A continuous function `f : [a, b] → ℝ` is bounded. -/

lemma recovered_0 {a b : ℝ} (hle : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
  first
  | exact _root_.lemma_3_3_1
  | solve | apply _root_.lemma_3_3_1 <;> assumption

#print axioms recovered_0

lemma recovered_1 {a b : ℝ} (hle : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ c ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f c ≤ f x := by
  first
  | exact _root_.theorem_3_3_2_min_helper
  | solve | apply _root_.theorem_3_3_2_min_helper <;> assumption

#print axioms recovered_1

lemma recovered_2 {a b : ℝ} (hle : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ d ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f x ≤ f d := by
  first
  | exact _root_.theorem_3_3_2_max_helper
  | solve | apply _root_.theorem_3_3_2_max_helper <;> assumption

#print axioms recovered_2

theorem recovered_3 {a b : ℝ} (hle : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∃ c ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f c ≤ f x) ∧
      (∃ d ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f x ≤ f d) := by
  first
  | exact _root_.theorem_3_3_2
  | solve | apply _root_.theorem_3_3_2 <;> assumption

#print axioms recovered_3

lemma recovered_4 (x : ℝ) :
    (fun x : ℝ => x ^ 2 + 1) 0 ≤ (fun x : ℝ => x ^ 2 + 1) x := by
  first
  | exact _root_.example_3_3_3_min_bound
  | solve | apply _root_.example_3_3_3_min_bound <;> assumption

#print axioms recovered_4

lemma recovered_5 {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 2) : x ^ 2 ≤ 4 := by
  first
  | exact _root_.example_3_3_3_sq_le_4
  | solve | apply _root_.example_3_3_3_sq_le_4 <;> assumption

#print axioms recovered_5

lemma recovered_6 {x : ℝ} (hx : x ∈ Set.Icc (-10 : ℝ) 10) : x ^ 2 ≤ 100 := by
  first
  | exact _root_.example_3_3_3_sq_le_100
  | solve | apply _root_.example_3_3_3_sq_le_100 <;> assumption

#print axioms recovered_6

lemma recovered_7 :
    (∀ x ∈ Set.Icc (-1 : ℝ) 2,
        (fun x : ℝ => x ^ 2 + 1) 0 ≤ (fun x : ℝ => x ^ 2 + 1) x) ∧
      (fun x : ℝ => x ^ 2 + 1) 0 = 1 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 2,
        (fun x : ℝ => x ^ 2 + 1) x ≤ (fun x : ℝ => x ^ 2 + 1) 2) ∧
      (fun x : ℝ => x ^ 2 + 1) 2 = 5 ∧
      (∀ x ∈ Set.Icc (-10 : ℝ) 10,
        (fun x : ℝ => x ^ 2 + 1) x ≤ (fun x : ℝ => x ^ 2 + 1) 10) ∧
      (∀ x ∈ Set.Icc (-10 : ℝ) 10,
        (fun x : ℝ => x ^ 2 + 1) x ≤ (fun x : ℝ => x ^ 2 + 1) (-10)) := by
  first
  | exact _root_.example_3_3_3
  | solve | apply _root_.example_3_3_3 <;> assumption

#print axioms recovered_7

lemma recovered_8 :
    (¬ ∃ c : ℝ, ∀ x : ℝ, (fun x : ℝ => x) c ≤ (fun x : ℝ => x) x) ∧
      (¬ ∃ d : ℝ, ∀ x : ℝ, (fun x : ℝ => x) x ≤ (fun x : ℝ => x) d) := by
  first
  | exact _root_.example_3_3_4
  | solve | apply _root_.example_3_3_4 <;> assumption

#print axioms recovered_8

lemma recovered_9 :
    ContinuousOn (fun x : ℝ => (1 : ℝ) / x) (Set.Ioo 0 1) ∧
      (¬ ∃ c ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 1,
        (fun x : ℝ => (1 : ℝ) / x) c ≤ (fun x : ℝ => (1 : ℝ) / x) x) ∧
      (¬ ∃ d ∈ Set.Ioo 0 1, ∀ x ∈ Set.Ioo 0 1,
        (fun x : ℝ => (1 : ℝ) / x) x ≤ (fun x : ℝ => (1 : ℝ) / x) d) ∧
      (∀ M : ℝ, ∃ x ∈ Set.Ioo 0 1, M ≤ (fun x : ℝ => (1 : ℝ) / x) x) ∧
      (∀ x ∈ Set.Ioo 0 1, 1 < (fun x : ℝ => (1 : ℝ) / x) x) ∧
      (∀ ε > 0, ∃ x ∈ Set.Ioo 0 1,
        |(fun x : ℝ => (1 : ℝ) / x) x - 1| < ε) := by
  first
  | exact _root_.example_3_3_5
  | solve | apply _root_.example_3_3_5 <;> assumption

#print axioms recovered_9

noncomputable def recovered_10 (x : ℝ) : ℝ := if x = 0 then 0 else (1 : ℝ) / x


example : @recovered_10 = @_root_.example_3_3_6_function := rfl
#print axioms recovered_10

lemma recovered_11 {x : ℝ} (hx : 0 < x) :
    example_3_3_6_function x = (1 : ℝ) / x := by
  first
  | exact _root_.example_3_3_6_function_pos
  | solve | apply _root_.example_3_3_6_function_pos <;> assumption

#print axioms recovered_11

lemma recovered_12 :
    ¬ ContinuousAt example_3_3_6_function 0 := by
  first
  | exact _root_.example_3_3_6_not_cont
  | solve | apply _root_.example_3_3_6_not_cont <;> assumption

#print axioms recovered_12

lemma recovered_13 :
    ∀ {d : ℝ}, d ∈ Set.Icc (0 : ℝ) 1 →
      ∃ x ∈ Set.Icc (0 : ℝ) 1,
        example_3_3_6_function d < example_3_3_6_function x := by
  first
  | exact _root_.example_3_3_6_no_max_point
  | solve | apply _root_.example_3_3_6_no_max_point <;> assumption

#print axioms recovered_13

lemma recovered_14 :
    ∀ M : ℝ, ∃ x ∈ Set.Icc (0 : ℝ) 1, M ≤ example_3_3_6_function x := by
  first
  | exact _root_.example_3_3_6_unbounded
  | solve | apply _root_.example_3_3_6_unbounded <;> assumption

#print axioms recovered_14

lemma recovered_15 :
    (¬ ContinuousAt example_3_3_6_function 0) ∧
      (¬ ∃ d ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        example_3_3_6_function x ≤ example_3_3_6_function d) ∧
      (∀ M : ℝ, ∃ x ∈ Set.Icc (0 : ℝ) 1, M ≤ example_3_3_6_function x) := by
  first
  | exact _root_.example_3_3_6
  | solve | apply _root_.example_3_3_6 <;> assumption

#print axioms recovered_15

lemma recovered_16 {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (ha : f a < 0) (hb : 0 < f b) :
    ∃ c ∈ Set.Ioo a b, f c = 0 := by
  first
  | exact _root_.lemma_3_3_7
  | solve | apply _root_.lemma_3_3_7 <;> assumption

#print axioms recovered_16

theorem recovered_17 {a b y : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hy : (f a < y ∧ y < f b) ∨ (f a > y ∧ y > f b)) :
    ∃ c ∈ Set.Ioo a b, f c = y := by
  first
  | exact _root_.theorem_3_3_8
  | solve | apply _root_.theorem_3_3_8 <;> assumption

#print axioms recovered_17

lemma recovered_18 :
    (fun x : ℝ => x ^ 3 - 2 * x ^ 2 + x - 1) 1 = -1 ∧
      (fun x : ℝ => x ^ 3 - 2 * x ^ 2 + x - 1) 2 = 1 ∧
      (fun x : ℝ => x ^ 3 - 2 * x ^ 2 + x - 1) ((3 : ℝ) / 2) < 0 ∧
      (fun x : ℝ => x ^ 3 - 2 * x ^ 2 + x - 1) ((7 : ℝ) / 4) < 0 ∧
      0 < (fun x : ℝ => x ^ 3 - 2 * x ^ 2 + x - 1) ((15 : ℝ) / 8) ∧
      ContinuousOn (fun x : ℝ => x ^ 3 - 2 * x ^ 2 + x - 1) (Set.Icc (1 : ℝ) 2) ∧
      ∃ c ∈ Set.Ioo (1 : ℝ) 2, (fun x : ℝ => x ^ 3 - 2 * x ^ 2 + x - 1) c = 0 := by
  first
  | exact _root_.example_3_3_9
  | solve | apply _root_.example_3_3_9 <;> assumption

#print axioms recovered_18

theorem recovered_19 {p : Polynomial ℝ} (hodd : Odd p.natDegree)
    (h₀ : p.leadingCoeff ≠ 0) : ∃ x : ℝ, p.eval x = 0 := by
  first
  | exact _root_.proposition_3_3_10
  | solve | apply _root_.proposition_3_3_10 <;> assumption

#print axioms recovered_19

lemma recovered_20 {k : ℕ} (hk : 1 < k) {y : ℝ} (hy : 1 < y) :
    0 < y ^ k - y := by
  first
  | exact _root_.example_3_3_11_pow_pos
  | solve | apply _root_.example_3_3_11_pow_pos <;> assumption

#print axioms recovered_20

lemma recovered_21 {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : 0 < y) :
    ∃ x : ℝ, 0 < x ∧ x ^ k = y := by
  first
  | exact _root_.example_3_3_11
  | solve | apply _root_.example_3_3_11 <;> assumption

#print axioms recovered_21

noncomputable def recovered_22 (x : ℝ) : ℝ := if x = 0 then 0 else Real.sin (1 / x)


example : @recovered_22 = @_root_.example_3_3_12_function := rfl
#print axioms recovered_22

lemma recovered_23 {x : ℝ} (hx : x ≠ 0) :
    example_3_3_12_function x = Real.sin (1 / x) := by
  first
  | exact _root_.example_3_3_12_function_of_ne
  | solve | apply _root_.example_3_3_12_function_of_ne <;> assumption

#print axioms recovered_23

lemma recovered_24 (x : ℝ) :
    example_3_3_12_function (-x) = -example_3_3_12_function x := by
  first
  | exact _root_.example_3_3_12_function_neg
  | solve | apply _root_.example_3_3_12_function_neg <;> assumption

#print axioms recovered_24

lemma recovered_25 (x : ℝ) :
    |example_3_3_12_function x| ≤ 1 := by
  first
  | exact _root_.example_3_3_12_abs_le_one
  | solve | apply _root_.example_3_3_12_abs_le_one <;> assumption

#print axioms recovered_25

lemma recovered_26 {a b : ℝ}
    (hzero : 0 ∉ Set.Icc a b) :
    ContinuousOn example_3_3_12_function (Set.Icc a b) := by
  first
  | exact _root_.example_3_3_12_continuous_on_nonzero
  | solve | apply _root_.example_3_3_12_continuous_on_nonzero <;> assumption

#print axioms recovered_26

lemma recovered_27 :
    ∀ ε > 0, ∃ t₁ t₂,
        0 < t₁ ∧ t₁ < t₂ ∧ t₂ < ε ∧
          example_3_3_12_function t₁ = -1 ∧
            example_3_3_12_function t₂ = 1 := by
  first
  | exact _root_.example_3_3_12_hits_pm_one
  | solve | apply _root_.example_3_3_12_hits_pm_one <;> assumption

#print axioms recovered_27

lemma recovered_28 {a b y : ℝ}
    (hy :
      (example_3_3_12_function a < y ∧ y < example_3_3_12_function b) ∨
        (example_3_3_12_function a > y ∧ y > example_3_3_12_function b)) :
    -1 < y ∧ y < 1 := by
  first
  | exact _root_.example_3_3_12_between_bounds
  | solve | apply _root_.example_3_3_12_between_bounds <;> assumption

#print axioms recovered_28

lemma recovered_29 :
    ¬ ContinuousAt example_3_3_12_function 0 := by
  first
  | exact _root_.example_3_3_12_not_cont
  | solve | apply _root_.example_3_3_12_not_cont <;> assumption

#print axioms recovered_29

lemma recovered_30 {a b y : ℝ}
    (ha : a < 0) (hb : 0 < b)
    (hy :
      (example_3_3_12_function a < y ∧ y < example_3_3_12_function b) ∨
        (example_3_3_12_function a > y ∧ y > example_3_3_12_function b)) :
    ∃ c ∈ Set.Ioo a b, example_3_3_12_function c = y := by
  first
  | exact _root_.example_3_3_12_IVT_cross_zero
  | solve | apply _root_.example_3_3_12_IVT_cross_zero <;> assumption

#print axioms recovered_30

lemma recovered_31 :
    (¬ ContinuousAt example_3_3_12_function 0) ∧
      (∀ {a b y : ℝ}, a < b →
        ((example_3_3_12_function a < y ∧ y < example_3_3_12_function b) ∨
          (example_3_3_12_function a > y ∧ y > example_3_3_12_function b)) →
          ∃ c ∈ Set.Ioo a b, example_3_3_12_function c = y) := by
  first
  | exact _root_.example_3_3_12
  | solve | apply _root_.example_3_3_12 <;> assumption

#print axioms recovered_31

lemma recovered_32 {a b : ℝ} {f : ℝ → ℝ} {xmin xmax : ℝ}
    (_hxmin : xmin ∈ Set.Icc a b) (_hxmax : xmax ∈ Set.Icc a b)
    (hmin : ∀ x ∈ Set.Icc a b, f xmin ≤ f x)
    (hmax : ∀ x ∈ Set.Icc a b, f x ≤ f xmax) :
    f '' Set.Icc a b ⊆ Set.Icc (f xmin) (f xmax) := by
  first
  | exact _root_.corollary_3_3_13_image_subset
  | solve | apply _root_.corollary_3_3_13_image_subset <;> assumption

#print axioms recovered_32

lemma recovered_33 {a b : ℝ} {f : ℝ → ℝ} {xmin xmax : ℝ}
    (hxmin : xmin ∈ Set.Icc a b) (hxmax : xmax ∈ Set.Icc a b)
    (hf : ContinuousOn f (Set.Icc a b))
    (_hmin : ∀ x ∈ Set.Icc a b, f xmin ≤ f x)
    (_hmax : ∀ x ∈ Set.Icc a b, f x ≤ f xmax)
    (hcd : f xmin < f xmax) :
    Set.Icc (f xmin) (f xmax) ⊆ f '' Set.Icc a b := by
  first
  | exact _root_.corollary_3_3_13_Icc_subset_image
  | solve | apply _root_.corollary_3_3_13_Icc_subset_image <;> assumption

#print axioms recovered_33

lemma recovered_34 {a b : ℝ} (hle : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∃ c d : ℝ, c ≤ d ∧ f '' Set.Icc a b = Set.Icc c d) ∨
      ∃ c : ℝ, f '' Set.Icc a b = {c} := by
  first
  | exact _root_.corollary_3_3_13
  | solve | apply _root_.corollary_3_3_13 <;> assumption

#print axioms recovered_34
end Section03
end Chap03



end Recovery_F_509ffac913c5fbd0c0590543
