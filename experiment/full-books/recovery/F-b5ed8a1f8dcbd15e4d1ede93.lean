import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap05.section05
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b5ed8a1f8dcbd15e4d1ede93



section Chap05
section Section05

open Set Filter Real
open BigOperators
open scoped BigOperators

/-  Definition 5.5.1. For a function `f : [a, b) → ℝ` that is Riemann integrable
on every `[a, c]` with `c < b`, we define `∫ a^b f` as the limit
`lim_{c → b⁻} ∫ a^c f` when it exists. For `f : [a, ∞) → ℝ`, integrable on
every `[a, c]`, we define `∫ a^∞ f` as `lim_{c → ∞} ∫ a^c f`. The improper
integral converges if the relevant limit exists and diverges otherwise. The
analogous definitions for a left-hand endpoint are similar. -/

def recovered_0 (f : ℝ → ℝ) (a b l : ℝ) : Prop :=
  (∀ c, c < b → MeasureTheory.IntegrableOn f (Set.Icc a c)) ∧
    Tendsto (fun c : ℝ => ∫ x in a..c, f x) (nhdsWithin b (Set.Iio b)) (nhds l)

/-  Improper integral over `[a, ∞)` converging to `l`. -/

example : @recovered_0 = @_root_.ImproperIntegralRight := rfl
#print axioms recovered_0

def recovered_1 (f : ℝ → ℝ) (a l : ℝ) : Prop :=
  (∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c)) ∧
    Tendsto (fun c : ℝ => ∫ x in a..c, f x) atTop (nhds l)

/-  Convergence of an improper integral on `[a, b)`. -/

example : @recovered_1 = @_root_.ImproperIntegralAtTop := rfl
#print axioms recovered_1

def recovered_2 (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ l, ImproperIntegralRight f a b l

/-  Convergence of an improper integral on `[a, ∞)`. -/

example : @recovered_2 = @_root_.ImproperIntegralRightConverges := rfl
#print axioms recovered_2

def recovered_3 (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ l, ImproperIntegralAtTop f a l

/-  Helper: `x ↦ 1 / x^p` is integrable on any interval `[1, c]`. -/

example : @recovered_3 = @_root_.ImproperIntegralAtTopConverges := rfl
#print axioms recovered_3

lemma recovered_4 (p c : ℝ) :
    MeasureTheory.IntegrableOn (fun x : ℝ => 1 / x ^ p) (Set.Icc (1 : ℝ) c) := by
  first
  | exact _root_.integrableOn_Icc_one_div_rpow
  | solve | apply _root_.integrableOn_Icc_one_div_rpow <;> assumption

#print axioms recovered_4

lemma recovered_5 {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p ≠ 1) :
    ∫ x in a..b, 1 / x ^ p = (b ^ (1 - p) - a ^ (1 - p)) / (1 - p) := by
  first
  | exact _root_.improperIntegral_p_test_integral_formula
  | solve | apply _root_.improperIntegral_p_test_integral_formula <;> assumption

#print axioms recovered_5

theorem recovered_6 (p : ℝ) :
    (p > 1 → ImproperIntegralAtTop (fun x : ℝ => 1 / x ^ p) 1 (1 / (p - 1))) ∧
      (0 < p → p ≤ 1 → ¬ ImproperIntegralAtTopConverges (fun x : ℝ => 1 / x ^ p) 1) ∧
      (0 < p → p < 1 →
        Tendsto (fun c : ℝ => ∫ x in c..(1 : ℝ), 1 / x ^ p)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (1 - p)))) ∧
      (p ≥ 1 → ¬ ∃ l : ℝ,
        Tendsto (fun c : ℝ => ∫ x in c..(1 : ℝ), 1 / x ^ p)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds l)) := by
  first
  | exact _root_.improperIntegral_p_test
  | solve | apply _root_.improperIntegral_p_test <;> assumption

#print axioms recovered_6

lemma recovered_7 {f : ℝ → ℝ} {a b : ℝ}
    (hb : b > a) (hInt : ∀ c > a, MeasureTheory.IntegrableOn f (Set.Icc a c)) :
    ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c) := by
  first
  | exact _root_.integrableOn_Icc_all
  | solve | apply _root_.integrableOn_Icc_all <;> assumption

#print axioms recovered_7

lemma recovered_8 {f : ℝ → ℝ} {a b : ℝ}
    (hb : b > a) (hInt : ∀ c > a, MeasureTheory.IntegrableOn f (Set.Icc a c)) :
    (fun c : ℝ => ∫ x in a..c, f x) =ᶠ[atTop]
      fun c => (∫ x in a..b, f x) + ∫ x in b..c, f x := by
  first
  | exact _root_.eventually_eq_integral_split
  | solve | apply _root_.eventually_eq_integral_split <;> assumption

#print axioms recovered_8

lemma recovered_9 {f : ℝ → ℝ} {a b l : ℝ}
    (hb : b > a) (hInt : ∀ c > a, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hbConv : ImproperIntegralAtTop f b l) :
    ImproperIntegralAtTop f a ((∫ x in a..b, f x) + l) := by
  first
  | exact _root_.improperIntegralAtTop_of_tail
  | solve | apply _root_.improperIntegralAtTop_of_tail <;> assumption

#print axioms recovered_9

lemma recovered_10 {f : ℝ → ℝ} {a b l : ℝ}
    (hb : b > a) (hInt : ∀ c > a, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (ha : ImproperIntegralAtTop f a l) :
    ImproperIntegralAtTop f b (l - ∫ x in a..b, f x) := by
  first
  | exact _root_.improperIntegralAtTop_tail_of
  | solve | apply _root_.improperIntegralAtTop_tail_of <;> assumption

#print axioms recovered_10

theorem recovered_11 {f : ℝ → ℝ} {a b : ℝ}
    (hb : b > a) (hInt : ∀ c > a, MeasureTheory.IntegrableOn f (Set.Icc a c)) :
    ImproperIntegralAtTopConverges f b ↔ ImproperIntegralAtTopConverges f a := by
  first
  | exact _root_.improperIntegral_tail_convergence
  | solve | apply _root_.improperIntegral_tail_convergence <;> assumption

#print axioms recovered_11

theorem recovered_12 {f : ℝ → ℝ} {a b l₁ l₂ : ℝ}
    (hb : b > a) (hInt : ∀ c > a, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (ha : ImproperIntegralAtTop f a l₁) (hbConv : ImproperIntegralAtTop f b l₂) :
    l₁ = (∫ x in a..b, f x) + l₂ := by
  first
  | exact _root_.improperIntegral_tail_value
  | solve | apply _root_.improperIntegral_tail_value <;> assumption

#print axioms recovered_12

lemma recovered_13 {f : ℝ → ℝ} {a s t : ℝ}
    (hInt : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hpos : ∀ x, a ≤ x → 0 ≤ f x)
    (has : a ≤ s) (hst : s ≤ t) :
    ∫ x in a..s, f x ≤ ∫ x in a..t, f x := by
  first
  | exact _root_.intervalIntegral_mono_upper
  | solve | apply _root_.intervalIntegral_mono_upper <;> assumption

#print axioms recovered_13

lemma recovered_14 {f : ℝ → ℝ} {a : ℝ}
    (hInt : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hpos : ∀ x, a ≤ x → 0 ≤ f x) :
    Monotone (fun t : ℝ => ∫ x in a..max t a, f x) := by
  first
  | exact _root_.monotone_integral_max
  | solve | apply _root_.monotone_integral_max <;> assumption

#print axioms recovered_14

lemma recovered_15 {f : ℝ → ℝ} {a l : ℝ}
    (hconv : ImproperIntegralAtTop f a l) :
    Tendsto (fun t : ℝ => ∫ x in a..max t a, f x) atTop (nhds l) := by
  first
  | exact _root_.tendsto_integral_max
  | solve | apply _root_.tendsto_integral_max <;> assumption

#print axioms recovered_15

lemma recovered_16 {f : ℝ → ℝ} {a : ℝ} :
    Set.range (fun t : ℝ => ∫ x in a..max t a, f x) =
      (fun t : ℝ => ∫ x in a..t, f x) '' {t : ℝ | a ≤ t} := by
  first
  | exact _root_.range_integral_max_eq_image
  | solve | apply _root_.range_integral_max_eq_image <;> assumption

#print axioms recovered_16

lemma recovered_17 {f : ℝ → ℝ} {a l : ℝ} {x : ℕ → ℝ}
    (hconv : ImproperIntegralAtTop f a l) (hx : Tendsto x atTop atTop) :
    Tendsto (fun n => ∫ t in a..x n, f t) atTop (nhds l) := by
  first
  | exact _root_.tendsto_integral_comp_seq
  | solve | apply _root_.tendsto_integral_comp_seq <;> assumption

#print axioms recovered_17

theorem recovered_18 {f : ℝ → ℝ} {a l : ℝ}
    (hInt : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hpos : ∀ x, a ≤ x → 0 ≤ f x)
    (hconv : ImproperIntegralAtTop f a l) :
    l = sSup ((fun t : ℝ => ∫ x in a..t, f x) '' {t : ℝ | a ≤ t}) ∧
      ∀ x : ℕ → ℝ,
        Tendsto x atTop atTop →
          (ImproperIntegralAtTop f a l ↔
            Tendsto (fun n => ∫ t in a..x n, f t) atTop (nhds l)) := by
  first
  | exact _root_.improperIntegral_nonneg_sup_and_seq
  | solve | apply _root_.improperIntegral_nonneg_sup_and_seq <;> assumption

#print axioms recovered_18

lemma recovered_19 {a : ℝ} {f g : ℝ → ℝ}
    (hbound : ∀ x, a ≤ x → |f x| ≤ g x) :
    ∀ x, a ≤ x → 0 ≤ g x := by
  first
  | exact _root_.comparison_nonneg_g
  | solve | apply _root_.comparison_nonneg_g <;> assumption

#print axioms recovered_19

lemma recovered_20 {a b c : ℝ} {f : ℝ → ℝ}
    (hIntf : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hb : a ≤ b) (hbc : b ≤ c) :
    (∫ x in a..c, f x) - (∫ x in a..b, f x) = ∫ x in b..c, f x := by
  first
  | exact _root_.integral_diff_eq_interval
  | solve | apply _root_.integral_diff_eq_interval <;> assumption

#print axioms recovered_20

lemma recovered_21 {a : ℝ} {f g : ℝ → ℝ}
    (hIntg : ∀ c, MeasureTheory.IntegrableOn g (Set.Icc a c))
    (hbound : ∀ x, a ≤ x → |f x| ≤ g x) :
    ∀ {c}, a ≤ c → |∫ x in a..c, f x| ≤ ∫ x in a..c, g x := by
  first
  | exact _root_.abs_integral_le_of_bound
  | solve | apply _root_.abs_integral_le_of_bound <;> assumption

#print axioms recovered_21

lemma recovered_22 {a : ℝ} {f g : ℝ → ℝ}
    (hIntf : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hIntg : ∀ c, MeasureTheory.IntegrableOn g (Set.Icc a c))
    (hbound : ∀ x, a ≤ x → |f x| ≤ g x) :
    ∀ {b c}, a ≤ b → b ≤ c →
      |(∫ x in a..c, f x) - (∫ x in a..b, f x)| ≤ ∫ x in b..c, g x := by
  first
  | exact _root_.abs_integral_diff_le
  | solve | apply _root_.abs_integral_diff_le <;> assumption

#print axioms recovered_22

lemma recovered_23 {a : ℝ} {f g : ℝ → ℝ} {lg : ℝ}
    (hIntf : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hIntg : ∀ c, MeasureTheory.IntegrableOn g (Set.Icc a c))
    (hbound : ∀ x, a ≤ x → |f x| ≤ g x)
    (hconv : ImproperIntegralAtTop g a lg) :
    Cauchy (Filter.map (fun c : ℝ => ∫ x in a..c, f x) atTop) := by
  first
  | exact _root_.cauchy_partial_integrals_of_comparison
  | solve | apply _root_.cauchy_partial_integrals_of_comparison <;> assumption

#print axioms recovered_23

lemma recovered_24 {F G : ℝ → ℝ} {lf lg : ℝ}
    (hF : Tendsto F atTop (nhds lf))
    (hG : Tendsto G atTop (nhds lg))
    (hbound : ∀ᶠ x in atTop, |F x| ≤ G x) :
    |lf| ≤ lg := by
  first
  | exact _root_.limit_abs_le
  | solve | apply _root_.limit_abs_le <;> assumption

#print axioms recovered_24

theorem recovered_25 {a : ℝ} {f g : ℝ → ℝ}
    (hIntf : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc a c))
    (hIntg : ∀ c, MeasureTheory.IntegrableOn g (Set.Icc a c))
    (hbound : ∀ x, a ≤ x → |f x| ≤ g x) :
    (∀ {lg : ℝ}, ImproperIntegralAtTop g a lg →
      ∃ lf : ℝ, ImproperIntegralAtTop f a lf ∧ |lf| ≤ lg) ∧
      (¬ ImproperIntegralAtTopConverges f a → ¬ ImproperIntegralAtTopConverges g a) := by
  first
  | exact _root_.improperIntegral_comparison
  | solve | apply _root_.improperIntegral_comparison <;> assumption

#print axioms recovered_25

lemma recovered_26 {a c : ℝ} (ha : 0 ≤ a) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ => (Real.sin (x ^ 2) * (x + 2)) / (x ^ 3 + 1))
      (Set.Icc a c) := by
  first
  | exact _root_.integrableOn_sin_sq_over_cubic_Icc
  | solve | apply _root_.integrableOn_sin_sq_over_cubic_Icc <;> assumption

#print axioms recovered_26

lemma recovered_27 {x : ℝ} (hx : 1 ≤ x) :
    |(Real.sin (x ^ 2) * (x + 2)) / (x ^ 3 + 1)| ≤ 3 / x ^ 2 := by
  first
  | exact _root_.bound_sin_sq_over_cubic
  | solve | apply _root_.bound_sin_sq_over_cubic <;> assumption

#print axioms recovered_27

lemma recovered_28 :
    ImproperIntegralAtTop (fun x : ℝ => 3 / x ^ 2) 1 3 := by
  first
  | exact _root_.improperIntegralAtTop_three_over_x_sq
  | solve | apply _root_.improperIntegralAtTop_three_over_x_sq <;> assumption

#print axioms recovered_28

theorem recovered_29 :
    ImproperIntegralAtTopConverges
      (fun x : ℝ => (Real.sin (x ^ 2) * (x + 2)) / (x ^ 3 + 1)) 0 := by
  first
  | exact _root_.improperIntegral_sin_sq_over_cubic_converges
  | solve | apply _root_.improperIntegral_sin_sq_over_cubic_converges <;> assumption

#print axioms recovered_29

lemma recovered_30 (k : ℝ) :
    Tendsto (fun x : ℝ => x + k) atTop atTop := by
  first
  | exact _root_.tendsto_add_const_atTop
  | solve | apply _root_.tendsto_add_const_atTop <;> assumption

#print axioms recovered_30

lemma recovered_31 {c : ℝ} (hc : 2 < c) :
    ∫ x in 2..c, 1 / (x - 1) = Real.log (c - 1) := by
  first
  | exact _root_.intervalIntegral_one_div_sub
  | solve | apply _root_.intervalIntegral_one_div_sub <;> assumption

#print axioms recovered_31

lemma recovered_32 {c : ℝ} (hc : 2 < c) :
    ∫ x in 2..c, 1 / (x + 1) = Real.log (c + 1) - Real.log 3 := by
  first
  | exact _root_.intervalIntegral_one_div_add
  | solve | apply _root_.intervalIntegral_one_div_add <;> assumption

#print axioms recovered_32

lemma recovered_33 {c : ℝ} (hc : 2 < c) :
    IntervalIntegrable (fun x : ℝ => 1 / (x - 1)) MeasureTheory.volume 2 c := by
  first
  | exact _root_.intervalIntegrable_one_div_sub
  | solve | apply _root_.intervalIntegrable_one_div_sub <;> assumption

#print axioms recovered_33

lemma recovered_34 {c : ℝ} (hc : 2 < c) :
    IntervalIntegrable (fun x : ℝ => 1 / (x + 1)) MeasureTheory.volume 2 c := by
  first
  | exact _root_.intervalIntegrable_one_div_add
  | solve | apply _root_.intervalIntegrable_one_div_add <;> assumption

#print axioms recovered_34

lemma recovered_35 {c : ℝ} (hc : 2 < c) :
    ∫ x in 2..c, 2 / (x ^ 2 - 1) =
      Real.log (c - 1) - Real.log (c + 1) + Real.log 3 := by
  first
  | exact _root_.intervalIntegral_two_over_x_sq_sub_one
  | solve | apply _root_.intervalIntegral_two_over_x_sq_sub_one <;> assumption

#print axioms recovered_35

lemma recovered_36 :
    Tendsto (fun c : ℝ => Real.log (c - 1) - Real.log (c + 1)) atTop (nhds 0) := by
  first
  | exact _root_.tendsto_log_sub_log_zero
  | solve | apply _root_.tendsto_log_sub_log_zero <;> assumption

#print axioms recovered_36

lemma recovered_37 :
    ¬ ImproperIntegralAtTopConverges (fun x : ℝ => 1 / (x - 1)) 2 ∧
      ¬ ImproperIntegralAtTopConverges (fun x : ℝ => 1 / (x + 1)) 2 := by
  first
  | exact _root_.divergence_shifted_one_div
  | solve | apply _root_.divergence_shifted_one_div <;> assumption

#print axioms recovered_37

lemma recovered_38 (c : ℝ) :
    MeasureTheory.IntegrableOn (fun x : ℝ => 2 / (x ^ 2 - 1)) (Set.Icc 2 c) := by
  first
  | exact _root_.integrableOn_two_over_x_sq_sub_one_Icc
  | solve | apply _root_.integrableOn_two_over_x_sq_sub_one_Icc <;> assumption

#print axioms recovered_38

theorem recovered_39 :
    ImproperIntegralAtTop (fun x : ℝ => 2 / (x ^ 2 - 1)) 2 (Real.log (3 : ℝ)) ∧
      ¬ ImproperIntegralAtTopConverges (fun x : ℝ => 1 / (x - 1)) 2 ∧
      ¬ ImproperIntegralAtTopConverges (fun x : ℝ => 1 / (x + 1)) 2 := by
  first
  | exact _root_.improperIntegral_partial_fraction_counterexample
  | solve | apply _root_.improperIntegral_partial_fraction_counterexample <;> assumption

#print axioms recovered_39

def recovered_40 (f : ℝ → ℝ) (a b l : ℝ) : Prop :=
  (∀ ⦃c d⦄, a < c → c < d → d < b → MeasureTheory.IntegrableOn f (Set.Icc c d)) ∧
    Tendsto (fun p : ℝ × ℝ => ∫ x in p.1..p.2, f x)
      (nhdsWithin a (Set.Ioi a) ×ˢ nhdsWithin b (Set.Iio b)) (nhds l)

/-  Definition 5.5.8 (whole line). If `f : ℝ → ℝ` is Riemann integrable on
every bounded interval `[a, b]`, then the improper integral `∫_{-∞}^{∞} f` is
defined as `lim_{c → -∞} lim_{d → ∞} ∫_{c}^{d} f`, when this limit exists. -/

example : @recovered_40 = @_root_.ImproperIntegralOpenInterval := rfl
#print axioms recovered_40

def recovered_41 (f : ℝ → ℝ) (l : ℝ) : Prop :=
  (∀ a b : ℝ, MeasureTheory.IntegrableOn f (Set.Icc a b)) ∧
    Tendsto (fun p : ℝ × ℝ => ∫ x in p.1..p.2, f x) (Filter.atBot ×ˢ Filter.atTop) (nhds l)

/- Helper: integrability of `x ↦ 1 / (1 + x^2)` on any closed interval. -/

example : @recovered_41 = @_root_.ImproperIntegralRealLine := rfl
#print axioms recovered_41

lemma recovered_42 (a b : ℝ) :
    MeasureTheory.IntegrableOn (fun x : ℝ => 1 / (1 + x ^ 2)) (Set.Icc a b) := by
  first
  | exact _root_.integrableOn_inv_one_plus_sq_Icc
  | solve | apply _root_.integrableOn_inv_one_plus_sq_Icc <;> assumption

#print axioms recovered_42

lemma recovered_43 (a b : ℝ) :
    (∫ x in a..b, 1 / (1 + x ^ 2)) = arctan b - arctan a := by
  first
  | exact _root_.intervalIntegral_inv_one_add_sq_eq_arctan
  | solve | apply _root_.intervalIntegral_inv_one_add_sq_eq_arctan <;> assumption

#print axioms recovered_43

lemma recovered_44 :
    Tendsto (fun p : ℝ × ℝ => arctan p.2 - arctan p.1) (Filter.atBot ×ˢ Filter.atTop)
      (nhds (π : ℝ)) := by
  first
  | exact _root_.tendsto_arctan_diff_atBot_atTop
  | solve | apply _root_.tendsto_arctan_diff_atBot_atTop <;> assumption

#print axioms recovered_44

theorem recovered_45 :
    ImproperIntegralRealLine (fun x : ℝ => 1 / (1 + x ^ 2)) Real.pi := by
  first
  | exact _root_.improperIntegral_real_line_inv_one_plus_sq
  | solve | apply _root_.improperIntegral_real_line_inv_one_plus_sq <;> assumption

#print axioms recovered_45

lemma recovered_46 {f : ℝ → ℝ}
    (hInt : ∀ a b : ℝ, MeasureTheory.IntegrableOn f (Set.Icc a b)) (a b : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  first
  | exact _root_.intervalIntegrable_of_integrableOn_Icc
  | solve | apply _root_.intervalIntegrable_of_integrableOn_Icc <;> assumption

#print axioms recovered_46

lemma recovered_47 {f : ℝ → ℝ}
    (hInt : ∀ a b : ℝ, MeasureTheory.IntegrableOn f (Set.Icc a b)) (a b : ℝ) :
    (∫ x in a..b, f x) = (∫ x in 0..b, f x) - (∫ x in 0..a, f x) := by
  first
  | exact _root_.intervalIntegral_eq_sub_base
  | solve | apply _root_.intervalIntegral_eq_sub_base <;> assumption

#print axioms recovered_47

lemma recovered_48 {f : ℝ → ℝ}
    (hInt : ∀ a b : ℝ, MeasureTheory.IntegrableOn f (Set.Icc a b)) {Lminus : ℝ}
    (hbot : Tendsto (fun t : ℝ => ∫ x in 0..t, f x) atBot (nhds Lminus)) (b : ℝ) :
    Tendsto (fun a : ℝ => ∫ x in a..b, f x) atBot (nhds ((∫ x in 0..b, f x) - Lminus)) := by
  first
  | exact _root_.tendsto_intervalIntegral_atBot_of_base
  | solve | apply _root_.tendsto_intervalIntegral_atBot_of_base <;> assumption

#print axioms recovered_48

lemma recovered_49 {f : ℝ → ℝ}
    (hInt : ∀ a b : ℝ, MeasureTheory.IntegrableOn f (Set.Icc a b))
    {Lminus Lplus : ℝ}
    (hbot : Tendsto (fun t : ℝ => ∫ x in 0..t, f x) atBot (nhds Lminus))
    (htop : Tendsto (fun t : ℝ => ∫ x in 0..t, f x) atTop (nhds Lplus)) :
    Tendsto (fun p : ℝ × ℝ => ∫ x in p.1..p.2, f x) (Filter.atBot ×ˢ Filter.atTop)
      (nhds (Lplus - Lminus)) := by
  first
  | exact _root_.tendsto_intervalIntegral_atBot_atTop_of_base
  | solve | apply _root_.tendsto_intervalIntegral_atBot_atTop_of_base <;> assumption

#print axioms recovered_49

theorem recovered_50 {f : ℝ → ℝ}
    (hInt : ∀ a b : ℝ, MeasureTheory.IntegrableOn f (Set.Icc a b)) :
    ((∃ g l,
        (∀ a, Tendsto (fun b : ℝ => ∫ x in a..b, f x) atTop (nhds (g a))) ∧
        Tendsto g atBot (nhds l)) ↔
      (∃ h l,
        (∀ b, Tendsto (fun a : ℝ => ∫ x in a..b, f x) atBot (nhds (h b))) ∧
        Tendsto h atTop (nhds l)))
    ∧
      (∀ g h l₁ l₂,
        (∀ a, Tendsto (fun b : ℝ => ∫ x in a..b, f x) atTop (nhds (g a))) →
        Tendsto g atBot (nhds l₁) →
        (∀ b, Tendsto (fun a : ℝ => ∫ x in a..b, f x) atBot (nhds (h b))) →
        Tendsto h atTop (nhds l₂) →
        l₁ = l₂)
    ∧
      ((∃ g l,
        (∀ a, Tendsto (fun b : ℝ => ∫ x in a..b, f x) atTop (nhds (g a))) ∧
        Tendsto g atBot (nhds l)) →
        ∃ l,
          ImproperIntegralRealLine f l ∧
            Tendsto (fun a : ℝ => ∫ x in (-a)..a, f x) atTop (nhds l)) := by
  first
  | exact _root_.improperIntegral_iterated_limits_symm
  | solve | apply _root_.improperIntegral_iterated_limits_symm <;> assumption

#print axioms recovered_50

theorem recovered_51 :
    (∀ a : ℝ, a < 0 →
      ¬ ImproperIntegralAtTopConverges (fun x : ℝ => if x = 0 then 0 else x / |x|) a) ∧
      Tendsto (fun a : ℝ => ∫ x in (-a)..a, (if x = 0 then 0 else x / |x|)) atTop (nhds 0) := by
  first
  | exact _root_.improperIntegral_sign_diverges_but_symmetric_zero
  | solve | apply _root_.improperIntegral_sign_diverges_but_symmetric_zero <;> assumption

#print axioms recovered_51

noncomputable def recovered_52 (x : ℝ) : ℝ := if x = 0 then 1 else Real.sin x / x

/-  Tail bound for the sinc primitive on positive intervals. -/

example : @recovered_52 = @_root_.sinc := rfl
#print axioms recovered_52

lemma recovered_53 {s t : ℝ} (hs : (1 : ℝ) ≤ s) (hst : s ≤ t) :
    |∫ x in s..t, _root_.sinc x| ≤ 3 / s := by
  first
  | exact _root_.sinc_tail_bound
  | solve | apply _root_.sinc_tail_bound <;> assumption

#print axioms recovered_53

lemma recovered_54 :
    ∃ L : ℝ, Tendsto (fun t : ℝ => ∫ x in (0 : ℝ)..t, _root_.sinc x) atTop (nhds L) := by
  first
  | exact _root_.sinc_primitive_tendsto_atTop_exists
  | solve | apply _root_.sinc_primitive_tendsto_atTop_exists <;> assumption

#print axioms recovered_54

lemma recovered_55 (x : ℝ) :
    _root_.sinc x = ∫ t in (0 : ℝ)..1, Real.cos (t * x) := by
  first
  | exact _root_.sinc_eq_integral_cos_mul
  | solve | apply _root_.sinc_eq_integral_cos_mul <;> assumption

#print axioms recovered_55

noncomputable def recovered_56 (a : ℝ) : MeasureTheory.Measure ℝ :=
  (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun x : ℝ => ENNReal.ofReal (Real.exp (-a * x)))


example : @recovered_56 = @_root_.muA := rfl
#print axioms recovered_56

lemma recovered_57 (a t : ℝ) (ha : 0 < a) :
    MeasureTheory.charFun (muA a) t = (1 : ℂ) / (a - t * Complex.I) := by
  first
  | exact _root_.charFun_muA
  | solve | apply _root_.charFun_muA <;> assumption

#print axioms recovered_57

lemma recovered_58 (a : ℝ) (ha : 0 < a) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x) * Real.sinc x) = Real.arctan (a⁻¹) := by
  first
  | exact _root_.damped_sinc_integral_eq_arctan
  | solve | apply _root_.damped_sinc_integral_eq_arctan <;> assumption

#print axioms recovered_58

lemma recovered_59
    (F : ℝ → ℝ) (hFcont : Continuous F) {L : ℝ} (hL : Tendsto F atTop (nhds L))
    (a : ℝ) (ha : 0 ≤ a) :
    MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-x) * F (a * x)) (Set.Ioi (0 : ℝ)) := by
  first
  | exact _root_.integrableOn_exp_mul_comp_of_tendsto
  | solve | apply _root_.integrableOn_exp_mul_comp_of_tendsto <;> assumption

#print axioms recovered_59

lemma recovered_60 (F : ℝ → ℝ) (L : ℝ)
    (hFcont : Continuous F) (hL : Tendsto F atTop (nhds L)) :
    Tendsto (fun n : ℕ => ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * F (((n : ℝ) + 1) * x))
      atTop (nhds L) := by
  first
  | exact _root_.abel_weighted_tendsto_of_tendsto
  | solve | apply _root_.abel_weighted_tendsto_of_tendsto <;> assumption

#print axioms recovered_60

lemma recovered_61
    (F : ℝ → ℝ) (hF0 : F 0 = 0)
    (hFderiv : ∀ x : ℝ, HasDerivAt F (Real.sinc x) x)
    {L : ℝ} (hL : Tendsto F atTop (nhds L)) (n : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * F (((n : ℝ) + 1) * x))
      = Real.arctan ((n : ℝ) + 1) := by
  first
  | exact _root_.weighted_primitive_eval
  | solve | apply _root_.weighted_primitive_eval <;> assumption

#print axioms recovered_61

theorem recovered_62 :
    ImproperIntegralRealLine _root_.sinc Real.pi ∧
      ¬ ∃ l : ℝ, ImproperIntegralRealLine (fun x : ℝ => |_root_.sinc x|) l := by
  first
  | exact _root_.improperIntegral_sinc_conditional
  | solve | apply _root_.improperIntegral_sinc_conditional <;> assumption

#print axioms recovered_62

theorem recovered_63 {f : ℝ → ℝ} {k : ℕ}
    (hmono : AntitoneOn f (Set.Ici (k : ℝ)))
    (hpos : ∀ x, (k : ℝ) ≤ x → 0 ≤ f x)
    (hInt : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc (k : ℝ) c)) :
    (Summable (fun n : ℕ => f (n + k)) ↔ ImproperIntegralAtTopConverges f k) ∧
      (∀ {l}, ImproperIntegralAtTop f k l →
        Summable (fun n : ℕ => f (n + k)) →
          l ≤ tsum (fun n : ℕ => f (n + k)) ∧
            tsum (fun n : ℕ => f (n + k)) ≤ f k + l) := by
  first
  | exact _root_.integral_test_for_series
  | solve | apply _root_.integral_test_for_series <;> assumption

#print axioms recovered_63

lemma recovered_64 (u : ℕ → ℝ) :
    ∀ N, (Finset.sum (Finset.range N) fun n => u n - u (n + 1)) = u 0 - u N := by
  first
  | exact _root_.sum_range_sub_telescope
  | solve | apply _root_.sum_range_sub_telescope <;> assumption

#print axioms recovered_64

lemma recovered_65 {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / (m : ℝ) ^ 2 ≥ 1 / (m : ℝ) - 1 / (m.succ : ℝ) := by
  first
  | exact _root_.inv_sq_ge_sub_inv_succ
  | solve | apply _root_.inv_sq_ge_sub_inv_succ <;> assumption

#print axioms recovered_65

lemma recovered_66 {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / (m.succ : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / (m.succ : ℝ) := by
  first
  | exact _root_.inv_sq_succ_le_sub_inv
  | solve | apply _root_.inv_sq_succ_le_sub_inv <;> assumption

#print axioms recovered_66
set_option maxHeartbeats 10000000 in
-- The following summation estimate needs extra heartbeats.

lemma recovered_67 {k : ℕ} (hk : 1 ≤ k) :
    1 / (k : ℝ) ≤ tsum (fun n : ℕ => (1 : ℝ) / ((n + k : ℕ) : ℝ) ^ 2) ∧
      tsum (fun n : ℕ => (1 : ℝ) / ((n + k : ℕ) : ℝ) ^ 2) ≤
        1 / (k : ℝ) ^ 2 + 1 / (k : ℝ) := by
  first
  | exact _root_.tail_bounds_one_div_nat_sq
  | solve | apply _root_.tail_bounds_one_div_nat_sq <;> assumption

#print axioms recovered_67

theorem recovered_68 {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) ∧
      ((Finset.sum (Finset.range (k - 1))
            (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) + 1 / (k : ℝ) ≤
        tsum (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2)) ∧
      (tsum (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) ≤
        Finset.sum (Finset.range (k - 1))
    (fun n : ℕ => (1 : ℝ) / (n.succ : ℝ) ^ 2) + 1 / (k : ℝ) +
          1 / ((k : ℝ) ^ 2))) := by
  first
  | exact _root_.series_one_div_nat_sq_bounds
  | solve | apply _root_.series_one_div_nat_sq_bounds <;> assumption

#print axioms recovered_68
end Section05
end Chap05



end Recovery_F_b5ed8a1f8dcbd15e4d1ede93
