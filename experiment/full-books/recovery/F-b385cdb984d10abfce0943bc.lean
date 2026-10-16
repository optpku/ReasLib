import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section02_part2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b385cdb984d10abfce0943bc




open Classical

section Chap04
section Section02

/-  Helper for Proposition 4.2.3: `|x|` is not real analytic at `0`. -/

lemma recovered_0 :
    ¬AnalyticAt ℝ (fun x : ℝ => |x|) 0 := by
  first
  | exact _root_.helperForProposition_4_2_3_notAnalyticAt_zero_abs
  | solve | apply _root_.helperForProposition_4_2_3_notAnalyticAt_zero_abs <;> assumption

#print axioms recovered_0

lemma recovered_1
    {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ => |x|) =ᶠ[nhds a] (fun x : ℝ => x) := by
  first
  | exact _root_.helperForProposition_4_2_3_eventuallyEq_abs_id_of_pos
  | solve | apply _root_.helperForProposition_4_2_3_eventuallyEq_abs_id_of_pos <;> assumption

#print axioms recovered_1

lemma recovered_2
    {a : ℝ} (ha : a < 0) :
    (fun x : ℝ => |x|) =ᶠ[nhds a] (fun x : ℝ => -x) := by
  first
  | exact _root_.helperForProposition_4_2_3_eventuallyEq_abs_negId_of_neg
  | solve | apply _root_.helperForProposition_4_2_3_eventuallyEq_abs_negId_of_neg <;> assumption

#print axioms recovered_2

lemma recovered_3
    {a : ℝ} (ha : a ≠ 0) :
    AnalyticAt ℝ (fun x : ℝ => |x|) a := by
  first
  | exact _root_.helperForProposition_4_2_3_analyticAt_abs_of_ne_zero
  | solve | apply _root_.helperForProposition_4_2_3_analyticAt_abs_of_ne_zero <;> assumption

#print axioms recovered_3

theorem recovered_4 :
    ¬DifferentiableAt ℝ (fun x : ℝ => |x|) 0 ∧
      ¬AnalyticAt ℝ (fun x : ℝ => |x|) 0 ∧
        ∀ a : ℝ, a ≠ 0 → AnalyticAt ℝ (fun x : ℝ => |x|) a := by
  first
  | exact _root_.abs_notDifferentiableAt_zero_notAnalyticAt_zero_analyticAt_nonzero
  | solve | apply _root_.abs_notDifferentiableAt_zero_notAnalyticAt_zero_analyticAt_nonzero <;> assumption

#print axioms recovered_4

lemma recovered_5
    {E : Set ℝ} (hE : IsOpen E) : HasNoIsolatedPoints E := by
  first
  | exact _root_.helperForTheorem_4_2_1_hasNoIsolatedPoints_of_isOpen
  | solve | apply _root_.helperForTheorem_4_2_1_hasNoIsolatedPoints_of_isOpen <;> assumption

#print axioms recovered_5

lemma recovered_6
    {E : Set ℝ} {a r : ℝ} (hr : 0 < r)
    (hI : Set.Ioo (a - r) (a + r) ⊆ E) :
    Set.Ioo (a - r) (a + r) =ᶠ[nhds a] E := by
  first
  | exact _root_.helperForTheorem_4_2_1_intervalEventuallyEq_set_at_center
  | solve | apply _root_.helperForTheorem_4_2_1_intervalEventuallyEq_set_at_center <;> assumption

#print axioms recovered_6

lemma recovered_7
    {E : Set ℝ} (f : E → ℝ) (a : E)
    (ha : IsRealAnalyticAt E f a) :
    AnalyticWithinAt ℝ (SubtypeExtension E f) E (a : ℝ) := by
  first
  | exact _root_.analyticWithinAt_subtypeExtension_of_isRealAnalyticAt
  | solve | apply _root_.analyticWithinAt_subtypeExtension_of_isRealAnalyticAt <;> assumption

#print axioms recovered_7

lemma recovered_8
    {E : Set ℝ} (g : E → ℝ) (hE : IsOpen E) (a : E)
    (ha : AnalyticWithinAt ℝ (SubtypeExtension E g) E (a : ℝ)) :
    IsRealAnalyticAt E g a := by
  first
  | exact _root_.isRealAnalyticAt_of_analyticWithinAt_subtypeExtension
  | solve | apply _root_.isRealAnalyticAt_of_analyticWithinAt_subtypeExtension <;> assumption

#print axioms recovered_8

lemma recovered_9
    {E : Set ℝ} (f : E → ℝ) (hf : IsRealAnalyticOn E f) :
    AnalyticOn ℝ (SubtypeExtension E f) E := by
  first
  | exact _root_.helperForTheorem_4_2_1_analyticOnSubtypeExtension_of_IsRealAnalyticOn
  | solve | apply _root_.helperForTheorem_4_2_1_analyticOnSubtypeExtension_of_IsRealAnalyticOn <;> assumption

#print axioms recovered_9

lemma recovered_10
    {E : Set ℝ} (g : E → ℝ) (hE : IsOpen E)
    (hAnalytic : AnalyticOn ℝ (SubtypeExtension E g) E) :
    IsRealAnalyticOn E g := by
  first
  | exact _root_.helperForTheorem_4_2_1_isRealAnalyticOn_of_analyticOnSubtypeExtension
  | solve | apply _root_.helperForTheorem_4_2_1_isRealAnalyticOn_of_analyticOnSubtypeExtension <;> assumption

#print axioms recovered_10

lemma recovered_11
    {E : Set ℝ} (f : E → ℝ) (hE : IsOpen E)
    (hAnalytic : AnalyticOn ℝ (SubtypeExtension E f) E) :
    ∀ k : ℕ, AnalyticOn ℝ (SubtypeExtension E (IteratedDerivativeSub E f k)) E := by
  first
  | exact _root_.helperForTheorem_4_2_1_analyticOnSubtypeExtension_iteratedDerivativeSub
  | solve | apply _root_.helperForTheorem_4_2_1_analyticOnSubtypeExtension_iteratedDerivativeSub <;> assumption

#print axioms recovered_11

lemma recovered_12
    {E : Set ℝ} (g : E → ℝ) (hg : IsRealAnalyticOn E g) :
    IsOnceDifferentiableSub E g := by
  first
  | exact _root_.helperForTheorem_4_2_1_isOnceDifferentiableSub_of_IsRealAnalyticOn
  | solve | apply _root_.helperForTheorem_4_2_1_isOnceDifferentiableSub_of_IsRealAnalyticOn <;> assumption

#print axioms recovered_12

theorem recovered_13
    {E : Set ℝ} (f : E → ℝ) (hf : IsRealAnalyticOn E f) :
    IsSmoothSub E f ∧
      ∀ k : ℕ,
        IsOnceDifferentiableSub E (IteratedDerivativeSub E f k) ∧
          IsRealAnalyticOn E (IteratedDerivativeSub E f k) := by
  first
  | exact _root_.realAnalyticOn_isSmooth_and_iteratedDerivative_realAnalytic
  | solve | apply _root_.realAnalyticOn_isSmooth_and_iteratedDerivative_realAnalytic <;> assumption

#print axioms recovered_13

lemma recovered_14
    {g : ℝ → ℝ} {a : ℝ} {s t : Set ℝ}
    (hst : s =ᶠ[nhds a] t) :
    ∀ k : ℕ, iteratedDerivWithin k g s a = iteratedDerivWithin k g t a := by
  first
  | exact _root_.helperForTheorem_4_2_2_iteratedDerivWithin_setChange_at_center
  | solve | apply _root_.helperForTheorem_4_2_2_iteratedDerivWithin_setChange_at_center <;> assumption

#print axioms recovered_14

lemma recovered_15
    {E : Set ℝ} (f : E → ℝ) (a : E) {r : ℝ} (hr : 0 < r)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (haI : (a : ℝ) ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)) :
    ∀ k : ℕ,
      IteratedDerivativeSub E f k a =
        IteratedDerivativeSub
          (Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r))
          (fun x : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) => f ⟨x, hI x.property⟩)
          k
          ⟨(a : ℝ), haI⟩ := by
  first
  | exact _root_.iteratedDerivativeSub_eq_intervalRestriction
  | solve | apply _root_.iteratedDerivativeSub_eq_intervalRestriction <;> assumption

#print axioms recovered_15

lemma recovered_16
    {a r : ℝ} (hr : 0 < r)
    (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hseries :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n)
    (haI : a ∈ Set.Ioo (a - r) (a + r)) :
    ∀ k : ℕ,
      IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f k ⟨a, haI⟩ =
        (Nat.factorial k : ℝ) * c k := by
  first
  | exact _root_.helperForTheorem_4_2_2_interval_center_factorial_coeff
  | solve | apply _root_.helperForTheorem_4_2_2_interval_center_factorial_coeff <;> assumption

#print axioms recovered_16

lemma recovered_17
    {E : Set ℝ} (f : E → ℝ) (a : E) (c : ℕ → ℝ)
    (hfac : ∀ n : ℕ, IteratedDerivativeSub E f n a = (Nat.factorial n : ℝ) * c n) :
    ∀ n : ℕ, IteratedDerivativeSub E f n a / (Nat.factorial n : ℝ) = c n := by
  first
  | exact _root_.helperForTheorem_4_2_2_coeff_rewrite_from_factorial_identity
  | solve | apply _root_.helperForTheorem_4_2_2_coeff_rewrite_from_factorial_identity <;> assumption

#print axioms recovered_17

theorem recovered_18
    {E : Set ℝ} (f : E → ℝ) (a : E) (hf : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (c : ℕ → ℝ)
    (hsummable :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hseries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n) :
    (∀ k : ℕ, IteratedDerivativeSub E f k a = (Nat.factorial k : ℝ) * c k) ∧
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ =
          ∑' n : ℕ,
            (IteratedDerivativeSub E f n a / (Nat.factorial n : ℝ)) *
              (x - (a : ℝ)) ^ n := by
  first
  | exact _root_.taylorFormula_iteratedDerivativeSub_eq_factorial_mul_coeff
  | solve | apply _root_.taylorFormula_iteratedDerivativeSub_eq_factorial_mul_coeff <;> assumption

#print axioms recovered_18

lemma recovered_19
    {E : Set ℝ} {a : ℝ} (ha : a ∈ interior E)
    {R_c R_d : ℝ} (hR_c : 0 < R_c) (hR_d : 0 < R_d) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R_c ∧ r ≤ R_d ∧ Set.Ioo (a - r) (a + r) ⊆ E := by
  first
  | exact _root_.helperForTheorem_4_2_3_exists_commonIntervalRadius
  | solve | apply _root_.helperForTheorem_4_2_3_exists_commonIntervalRadius <;> assumption

#print axioms recovered_19

lemma recovered_20
    {E : Set ℝ} {f : E → ℝ} {a r R : ℝ} {u : ℕ → ℝ}
    (hI : Set.Ioo (a - r) (a + r) ⊆ E) (hrR : r ≤ R)
    (hu :
      ∀ x : ℝ, ∀ hxE : x ∈ E, |x - a| < R →
        Summable (fun n : ℕ => u n * (x - a) ^ n) ∧
          f ⟨x, hxE⟩ = ∑' n : ℕ, u n * (x - a) ^ n) :
    ∀ x : ℝ, ∀ hx : x ∈ Set.Ioo (a - r) (a + r),
      Summable (fun n : ℕ => u n * (x - a) ^ n) ∧
        f ⟨x, hI hx⟩ = ∑' n : ℕ, u n * (x - a) ^ n := by
  first
  | exact _root_.helperForTheorem_4_2_3_seriesData_on_commonInterval
  | solve | apply _root_.helperForTheorem_4_2_3_seriesData_on_commonInterval <;> assumption

#print axioms recovered_20

lemma recovered_21
    {E : Set ℝ} (f : E → ℝ) (a : E) (ha : (a : ℝ) ∈ interior E)
    {r : ℝ} (hr : 0 < r)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (u : ℕ → ℝ)
    (hseriesData :
      ∀ x : ℝ, ∀ hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => u n * (x - (a : ℝ)) ^ n) ∧
          f ⟨x, hI hx⟩ = ∑' n : ℕ, u n * (x - (a : ℝ)) ^ n) :
    IsRealAnalyticAt E f a := by
  first
  | exact _root_.helperForTheorem_4_2_3_isRealAnalyticAt_of_intervalSeriesData
  | solve | apply _root_.helperForTheorem_4_2_3_isRealAnalyticAt_of_intervalSeriesData <;> assumption

#print axioms recovered_21

lemma recovered_22
    {E : Set ℝ} {f : E → ℝ} {a : E} {c d : ℕ → ℝ}
    (hc : ∀ n : ℕ, IteratedDerivativeSub E f n a = (Nat.factorial n : ℝ) * c n)
    (hd : ∀ n : ℕ, IteratedDerivativeSub E f n a = (Nat.factorial n : ℝ) * d n) :
    ∀ n : ℕ, c n = d n := by
  first
  | exact _root_.helperForTheorem_4_2_3_cancel_factorial
  | solve | apply _root_.helperForTheorem_4_2_3_cancel_factorial <;> assumption

#print axioms recovered_22

theorem recovered_23
    {E : Set ℝ} (f : E → ℝ) (a : E)
    (ha : (a : ℝ) ∈ interior E)
    (c d : ℕ → ℝ) {R_c R_d : ℝ} (hR_c : 0 < R_c) (hR_d : 0 < R_d)
    (hc :
      ∀ x : ℝ, ∀ hxE : x ∈ E, |x - (a : ℝ)| < R_c →
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n) ∧
          f ⟨x, hxE⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    (hd :
      ∀ x : ℝ, ∀ hxE : x ∈ E, |x - (a : ℝ)| < R_d →
        Summable (fun n : ℕ => d n * (x - (a : ℝ)) ^ n) ∧
          f ⟨x, hxE⟩ = ∑' n : ℕ, d n * (x - (a : ℝ)) ^ n) :
    ∀ n : ℕ, c n = d n := by
  exact _root_.powerSeries_coefficients_unique f a ha c d hR_c hR_d hc hd

#print axioms recovered_23

lemma recovered_24
    {x : ℝ} (hx : |x| < 1) : ‖x‖ < 1 := by
  first
  | exact _root_.helperForProposition_4_2_4_norm_lt_one_of_abs_lt_one
  | solve | apply _root_.helperForProposition_4_2_4_norm_lt_one_of_abs_lt_one <;> assumption

#print axioms recovered_24

lemma recovered_25
    {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => x ^ n) ((1 - x)⁻¹) := by
  first
  | exact _root_.helperForProposition_4_2_4_hasSum_geometric
  | solve | apply _root_.helperForProposition_4_2_4_hasSum_geometric <;> assumption

#print axioms recovered_25

lemma recovered_26
    {x : ℝ} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, x ^ n) = 1 / (1 - x) := by
  first
  | exact _root_.helperForProposition_4_2_4_tsum_eq_one_div_form
  | solve | apply _root_.helperForProposition_4_2_4_tsum_eq_one_div_form <;> assumption

#print axioms recovered_26

theorem recovered_27
    (x : ℝ) (hx : |x| < 1) :
    Summable (fun n : ℕ => x ^ n) ∧
      (∑' n : ℕ, x ^ n) = 1 / (1 - x) := by
  first
  | exact _root_.geometricSeries_converges_and_tsum_eq_inv_one_sub
  | solve | apply _root_.geometricSeries_converges_and_tsum_eq_inv_one_sub <;> assumption

#print axioms recovered_27

lemma recovered_28
    {x : ℝ} (hx : |x - (1 / 2 : ℝ)| < (1 / 2 : ℝ)) :
    ‖(2 : ℝ) * (x - (1 / 2 : ℝ))‖ < 1 := by
  first
  | exact _root_.helperForProposition_4_2_5_norm_lt_one_scaledShift
  | solve | apply _root_.helperForProposition_4_2_5_norm_lt_one_scaledShift <;> assumption

#print axioms recovered_28

lemma recovered_29
    (x : ℝ) (n : ℕ) :
    (2 : ℝ) ^ (n + 1) * (x - (1 / 2 : ℝ)) ^ n =
      2 * ((2 : ℝ) * (x - (1 / 2 : ℝ))) ^ n := by
  first
  | exact _root_.helperForProposition_4_2_5_term_rewrite_to_scaledGeometric
  | solve | apply _root_.helperForProposition_4_2_5_term_rewrite_to_scaledGeometric <;> assumption

#print axioms recovered_29

lemma recovered_30
    {x : ℝ} (hx : |x - (1 / 2 : ℝ)| < (1 / 2 : ℝ)) :
    HasSum
      (fun n : ℕ => (2 : ℝ) ^ (n + 1) * (x - (1 / 2 : ℝ)) ^ n)
      (2 * (1 - (2 : ℝ) * (x - (1 / 2 : ℝ)))⁻¹) := by
  first
  | exact _root_.helperForProposition_4_2_5_hasSum_centeredSeries
  | solve | apply _root_.helperForProposition_4_2_5_hasSum_centeredSeries <;> assumption

#print axioms recovered_30

lemma recovered_31
    (x : ℝ) :
    2 * (1 - (2 : ℝ) * (x - (1 / 2 : ℝ)))⁻¹ = 1 / (1 - x) := by
  first
  | exact _root_.helperForProposition_4_2_5_sumValue_rewrite
  | solve | apply _root_.helperForProposition_4_2_5_sumValue_rewrite <;> assumption

#print axioms recovered_31

theorem recovered_32
    (x : ℝ) (hx : |x - (1 / 2 : ℝ)| < (1 / 2 : ℝ)) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (n + 1) * (x - (1 / 2 : ℝ)) ^ n) ∧
      (∑' n : ℕ, (2 : ℝ) ^ (n + 1) * (x - (1 / 2 : ℝ)) ^ n) = 1 / (1 - x) := by
  first
  | exact _root_.centeredGeometricSeries_converges_and_tsum_eq_inv_one_sub
  | solve | apply _root_.centeredGeometricSeries_converges_and_tsum_eq_inv_one_sub <;> assumption

#print axioms recovered_32
end Section02
end Chap04



end Recovery_F_b385cdb984d10abfce0943bc
