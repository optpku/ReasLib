import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section02_part3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0c2d5503d2ec07eec22e1d46




open Classical

section Chap04
section Section02

/-  Helper for Proposition 4.2.6: smoothness of the shifted monomial with
constant factor. -/

lemma recovered_0
    (n : ℕ) (a c : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ => c * (x - a) ^ n) := by
  first
  | exact _root_.helperForProposition_4_2_6_contDiff_shiftedMonomial_constMul
  | solve | apply _root_.helperForProposition_4_2_6_contDiff_shiftedMonomial_constMul <;> assumption

#print axioms recovered_0

lemma recovered_1
    (n k : ℕ) (a x : ℝ) :
    iteratedDeriv k (fun y : ℝ => (y - a) ^ n) x =
      Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k) := by
  first
  | exact _root_.helperForProposition_4_2_6_iteratedDeriv_shiftedMonomial_fallingProd
  | solve | apply _root_.helperForProposition_4_2_6_iteratedDeriv_shiftedMonomial_fallingProd <;> assumption

#print axioms recovered_1

lemma recovered_2
    (n k : ℕ) (a c x : ℝ) :
    iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x =
      c * (Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k)) := by
  first
  | exact _root_.iteratedDeriv_constMul_shiftedMonomial_fallingProd
  | solve | apply _root_.iteratedDeriv_constMul_shiftedMonomial_fallingProd <;> assumption

#print axioms recovered_2

lemma recovered_3
    (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) =
      (Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ) := by
  first
  | exact _root_.helperForProposition_4_2_6_fallingProd_eq_factorialRatio
  | solve | apply _root_.helperForProposition_4_2_6_fallingProd_eq_factorialRatio <;> assumption

#print axioms recovered_3

lemma recovered_4
    (n : ℕ) {k : ℕ} (hnk : n < k) :
    Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) = 0 := by
  first
  | exact _root_.helperForProposition_4_2_6_fallingProd_eq_zero_of_lt
  | solve | apply _root_.helperForProposition_4_2_6_fallingProd_eq_zero_of_lt <;> assumption

#print axioms recovered_4

theorem recovered_5
    (n : ℕ) (a c : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ => c * (x - a) ^ n) ∧
      (∀ k : ℕ, k ≤ n →
        ∀ x : ℝ,
          iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x =
            c * ((Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ)) * (x - a) ^ (n - k)) ∧
      (∀ k : ℕ, n < k →
        ∀ x : ℝ,
          iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x = 0) := by
  first
  | exact _root_.iteratedDeriv_monomial_shifted_const_mul
  | solve | apply _root_.iteratedDeriv_monomial_shifted_const_mul <;> assumption

#print axioms recovered_5

theorem recovered_6
    (a b : ℝ) (n : ℕ) (x : ℝ) :
    (x - a) ^ n =
      Finset.sum (Finset.range (n + 1))
        (fun m =>
          ((Nat.factorial n : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ))) *
            (b - a) ^ (n - m) * (x - b) ^ m) := by
  first
  | exact _root_.shiftedPower_eq_sum_factorial_ratio_mul_shiftedPowers
  | solve | apply _root_.shiftedPower_eq_sum_factorial_ratio_mul_shiftedPowers <;> assumption

#print axioms recovered_6

lemma recovered_7
    (r x : ℝ) (hr : 0 < r) (hx : |x| < r) :
    |x / r| < 1 := by
  first
  | exact _root_.helperForProposition_4_2_8_absRatio_lt_one
  | solve | apply _root_.helperForProposition_4_2_8_absRatio_lt_one <;> assumption

#print axioms recovered_7

lemma recovered_8
    (r x : ℝ) :
    (fun n : ℕ => (x / r) ^ n) = (fun n : ℕ => x ^ n * (r⁻¹) ^ n) := by
  first
  | exact _root_.helperForProposition_4_2_8_geometricRatioPow_rewrite
  | solve | apply _root_.helperForProposition_4_2_8_geometricRatioPow_rewrite <;> assumption

#print axioms recovered_8

lemma recovered_9
    (r x : ℝ) (hr : 0 < r) (hx : |x| < r) :
    r / (r - x) = (1 - x / r)⁻¹ := by
  first
  | exact _root_.helperForProposition_4_2_8_scaledFraction_eq_geometricClosedForm
  | solve | apply _root_.helperForProposition_4_2_8_scaledFraction_eq_geometricClosedForm <;> assumption

#print axioms recovered_9

theorem recovered_10
    (r x : ℝ) (hr : 0 < r) (hx : |x| < r) :
    r / (r - x) = ∑' n : ℕ, x ^ n * (r⁻¹) ^ n := by
  first
  | exact _root_.scaledGeometricSeries_tsum_eq_r_div_r_sub
  | solve | apply _root_.scaledGeometricSeries_tsum_eq_r_div_r_sub <;> assumption

#print axioms recovered_10

lemma recovered_11
    (r x : ℝ) (m n : ℕ) :
    ((Nat.factorial (n + m) : ℝ) /
        ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
      x ^ n * (r⁻¹) ^ (n + m) =
      (r⁻¹) ^ m * ((Nat.choose (n + m) m : ℝ) * (x / r) ^ n) := by
  first
  | exact _root_.factorialRatioTerm_eq_scaledChooseGeometricTerm
  | solve | apply _root_.factorialRatioTerm_eq_scaledChooseGeometricTerm <;> assumption

#print axioms recovered_11

lemma recovered_12
    (r x : ℝ) (m : ℕ) (hr : 0 < r) (hx : |x| < r) :
    r / (r - x) ^ (m + 1) = (r⁻¹) ^ m * (1 / (1 - x / r) ^ (m + 1)) := by
  first
  | exact _root_.helperForProposition_4_2_9_lhs_eq_scaledClosedForm
  | solve | apply _root_.helperForProposition_4_2_9_lhs_eq_scaledClosedForm <;> assumption

#print axioms recovered_12

lemma recovered_13
    (r x : ℝ) (m : ℕ) (hr : 0 < r) (hx : |x| < r) :
    (∑' n : ℕ,
        ((Nat.factorial (n + m) : ℝ) /
            ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
          x ^ n * (r⁻¹) ^ (n + m)) =
      (r⁻¹) ^ m * (1 / (1 - x / r) ^ (m + 1)) := by
  first
  | exact _root_.helperForProposition_4_2_9_tsum_targetTerm_eq_scaledClosedForm
  | solve | apply _root_.helperForProposition_4_2_9_tsum_targetTerm_eq_scaledClosedForm <;> assumption

#print axioms recovered_13

lemma recovered_14
    (r x : ℝ) (m : ℕ) (hr : 0 < r) (hx : |x| < r) :
    Summable
      (fun n : ℕ =>
        |((Nat.factorial (n + m) : ℝ) /
            ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
          x ^ n * (r⁻¹) ^ (n + m)|) := by
  first
  | exact _root_.helperForProposition_4_2_9_summable_abs_targetTerm
  | solve | apply _root_.helperForProposition_4_2_9_summable_abs_targetTerm <;> assumption

#print axioms recovered_14

theorem recovered_15
    (r x : ℝ) (m : ℕ) (hr : 0 < r) (hx : |x| < r) :
    r / (r - x) ^ (m + 1) =
        ∑' n : ℕ,
          ((Nat.factorial (n + m) : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
            x ^ n * (r⁻¹) ^ (n + m) ∧
      Summable
        (fun n : ℕ =>
          |((Nat.factorial (n + m) : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
            x ^ n * (r⁻¹) ^ (n + m)|) := by
  first
  | exact _root_.scaledGeometricSeries_higherDerivative_tsum_and_absConvergence
  | solve | apply _root_.scaledGeometricSeries_higherDerivative_tsum_and_absConvergence <;> assumption

#print axioms recovered_15

lemma recovered_16
    (b s : ℝ) (hs : 0 < s) :
    b - s < b + s := by
  first
  | exact _root_.helperForProposition_4_2_10_interval_left_right_strict
  | solve | apply _root_.helperForProposition_4_2_10_interval_left_right_strict <;> assumption

#print axioms recovered_16

lemma recovered_17
    (a0 b r s : ℝ) (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo (a0 - r) (a0 + r)) :
    (a0 - r ≤ b - s) ∧ (b + s ≤ a0 + r) := by
  first
  | exact _root_.helperForProposition_4_2_10_endpoint_bounds_of_Ioo_subset
  | solve | apply _root_.helperForProposition_4_2_10_endpoint_bounds_of_Ioo_subset <;> assumption

#print axioms recovered_17

lemma recovered_18
    (a0 b r s : ℝ)
    (hleft : a0 - r ≤ b - s) (hright : b + s ≤ a0 + r) :
    |a0 - b| ≤ r - s := by
  first
  | exact _root_.helperForProposition_4_2_10_abs_le_radius_subradius
  | solve | apply _root_.helperForProposition_4_2_10_abs_le_radius_subradius <;> assumption

#print axioms recovered_18

lemma recovered_19
    (a0 b r s : ℝ) (habs : |a0 - b| ≤ r - s) (hs : 0 < s) :
    |a0 - b| < r := by
  first
  | exact _root_.helperForProposition_4_2_10_abs_lt_radius_of_subradius_bound
  | solve | apply _root_.helperForProposition_4_2_10_abs_lt_radius_of_subradius_bound <;> assumption

#print axioms recovered_19

theorem recovered_20
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)) :
    |(a : ℝ) - b| ≤ r - s ∧ |(a : ℝ) - b| < r := by
  first
  | exact _root_.center_distance_le_radius_subradius_of_interval_subset
  | solve | apply _root_.center_distance_le_radius_subradius_of_interval_subset <;> assumption

#print axioms recovered_20

lemma recovered_21
    (a r ε : ℝ) (hr : 0 < r) (hε0 : 0 < ε) (hεr : ε < r) :
    a + (r - ε) ∈ Set.Ioo (a - r) (a + r) := by
  first
  | exact _root_.helperForProposition_4_2_11_subradius_point_mem_interval
  | solve | apply _root_.helperForProposition_4_2_11_subradius_point_mem_interval <;> assumption

#print axioms recovered_21

lemma recovered_22
    {E : Set ℝ} (a : E) {r ε : ℝ} (c : ℕ → ℝ)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hr : 0 < r) (hε0 : 0 < ε) (hεr : ε < r) :
    Summable (fun n : ℕ => c n * (r - ε) ^ n) := by
  first
  | exact _root_.helperForProposition_4_2_11_summable_scaled_terms_at_subradius
  | solve | apply _root_.helperForProposition_4_2_11_summable_scaled_terms_at_subradius <;> assumption

#print axioms recovered_22

lemma recovered_23
    (u : ℕ → ℝ) (hu : Summable u) :
    ∃ B : ℝ, ∀ n : ℕ, |u n| ≤ B := by
  first
  | exact _root_.helperForProposition_4_2_11_exists_abs_bound_of_summable
  | solve | apply _root_.helperForProposition_4_2_11_exists_abs_bound_of_summable <;> assumption

#print axioms recovered_23

lemma recovered_24
    (c : ℕ → ℝ) {ρ K : ℝ} (hρ : 0 < ρ)
    (hK : ∀ n : ℕ, |c n * ρ ^ n| ≤ K) :
    ∀ n : ℕ, |c n| ≤ K * (ρ⁻¹) ^ n := by
  first
  | exact _root_.helperForProposition_4_2_11_coeff_bound_from_scaled_bound
  | solve | apply _root_.helperForProposition_4_2_11_coeff_bound_from_scaled_bound <;> assumption

#print axioms recovered_24

theorem recovered_25
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    (ε : ℝ) (hε0 : 0 < ε) (hεr : ε < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |c n| ≤ C * ((r - ε)⁻¹) ^ n := by
  first
  | exact _root_.powerSeries_coeff_norm_le_of_subradius
  | solve | apply _root_.powerSeries_coeff_norm_le_of_subradius <;> assumption

#print axioms recovered_25

theorem recovered_26
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)) :
    ∀ m : ℕ,
      Summable
        (fun n : ℕ =>
          |((Nat.factorial (n + m) : ℝ) /
                ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
              (b - (a : ℝ)) ^ n * c (n + m)|) := by
  exact _root_.shifted_coeffSeries_absSummable_of_interval_subset a f hanalytic hr c hI hsummable hpowerSeries (b := b) (s := s) hs hsub

#print axioms recovered_26
end Section02
end Chap04



end Recovery_F_0c2d5503d2ec07eec22e1d46
