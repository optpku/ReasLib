import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section02_part3
import Analysis2_Tao_2022.Chap04.section02_part2
import ReasLib.Algebra.Factorial
import ReasLib.Analysis.Analytic.RealPowerSeries
import ReasLib.Analysis.Calculus.IteratedDeriv
import ReasLib.Analysis.Real.Interval
import ReasLib.Analysis.SpecificLimits.GeometricSeries
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0c2d5503d2ec07eec22e1d46

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




open Classical

section Chap04
section Section02

                                                                         
                   

lemma recovered_0
    (n : ℕ) (a c : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ => c * (x - a) ^ n) := by
  exact contDiff_const.mul ((contDiff_id.sub contDiff_const).pow n)
#print axioms recovered_0
alias «helperForProposition_4_2_6_contDiff_shiftedMonomial_constMul» := recovered_0

lemma recovered_1
    (n k : ℕ) (a x : ℝ) :
    iteratedDeriv k (fun y : ℝ => (y - a) ^ n) x =
      Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k) := by
  first
  | exact _root_.ReasLib.iteratedDeriv_sub_pow
  | exact _root_.ReasLib.iteratedDeriv_sub_pow (n := n) (k := k) (a := a) (x := x)
  | solve | apply _root_.ReasLib.iteratedDeriv_sub_pow <;> assumption
  | solve | symm; apply _root_.ReasLib.iteratedDeriv_sub_pow <;> assumption

#print axioms recovered_1
alias «helperForProposition_4_2_6_iteratedDeriv_shiftedMonomial_fallingProd» := recovered_1

lemma recovered_2
    (n k : ℕ) (a c x : ℝ) :
    iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x =
      c * (Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k)) := by
  first
  | exact _root_.ReasLib.iteratedDeriv_const_mul_sub_pow
  | exact _root_.ReasLib.iteratedDeriv_const_mul_sub_pow (n := n) (k := k) (a := a) (c := c) (x := x)
  | solve | apply _root_.ReasLib.iteratedDeriv_const_mul_sub_pow <;> assumption
  | solve | symm; apply _root_.ReasLib.iteratedDeriv_const_mul_sub_pow <;> assumption

#print axioms recovered_2
alias «helperForProposition_4_2_6_iteratedDeriv_constMul_shiftedMonomial_fallingProd» := recovered_2

lemma recovered_3
    (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) =
      (Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ) := by
  first
  | exact _root_.ReasLib.prod_range_sub_natCast_eq_factorial_div
  | exact _root_.ReasLib.prod_range_sub_natCast_eq_factorial_div (n := n) (k := k) (hk := hk)
  | solve | apply _root_.ReasLib.prod_range_sub_natCast_eq_factorial_div <;> assumption
  | solve | symm; apply _root_.ReasLib.prod_range_sub_natCast_eq_factorial_div <;> assumption

#print axioms recovered_3
alias «helperForProposition_4_2_6_fallingProd_eq_factorialRatio» := recovered_3

lemma recovered_4
    (n : ℕ) {k : ℕ} (hnk : n < k) :
    Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) = 0 := by
  first
  | exact _root_.ReasLib.prod_range_sub_natCast_eq_zero
  | exact _root_.ReasLib.prod_range_sub_natCast_eq_zero (n := n) (k := k) (hnk := hnk)
  | solve | apply _root_.ReasLib.prod_range_sub_natCast_eq_zero <;> assumption
  | solve | symm; apply _root_.ReasLib.prod_range_sub_natCast_eq_zero <;> assumption

#print axioms recovered_4
alias «helperForProposition_4_2_6_fallingProd_eq_zero_of_lt» := recovered_4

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
  | exact _root_.ReasLib.iteratedDeriv_const_mul_sub_pow_spec
  | exact _root_.ReasLib.iteratedDeriv_const_mul_sub_pow_spec (n := n) (a := a) (c := c)
  | solve | apply _root_.ReasLib.iteratedDeriv_const_mul_sub_pow_spec <;> assumption
  | solve | symm; apply _root_.ReasLib.iteratedDeriv_const_mul_sub_pow_spec <;> assumption

#print axioms recovered_5
alias «iteratedDeriv_monomial_shifted_const_mul» := recovered_5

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
  | exact _root_.shiftedPower_eq_sum_factorial_ratio_mul_shiftedPowers (a := a) (b := b) (n := n) (x := x)
  | solve | apply _root_.shiftedPower_eq_sum_factorial_ratio_mul_shiftedPowers <;> assumption
  | solve | symm; apply _root_.shiftedPower_eq_sum_factorial_ratio_mul_shiftedPowers <;> assumption

#print axioms recovered_6
alias «shiftedPower_eq_sum_factorial_ratio_mul_shiftedPowers» := recovered_6

lemma recovered_7
    (r x : ℝ) (hr : 0 < r) (hx : |x| < r) :
    |x / r| < 1 := by
  rw [abs_div, abs_of_pos hr]
  exact (div_lt_one hr).2 hx
#print axioms recovered_7
alias «helperForProposition_4_2_8_absRatio_lt_one» := recovered_7

lemma recovered_8
    (r x : ℝ) :
    (fun n : ℕ => (x / r) ^ n) = (fun n : ℕ => x ^ n * (r⁻¹) ^ n) := by
  funext n
  rw [div_eq_mul_inv, mul_pow]
#print axioms recovered_8
alias «helperForProposition_4_2_8_geometricRatioPow_rewrite» := recovered_8

lemma recovered_9
    (r x : ℝ) (hr : 0 < r) (hx : |x| < r) :
    r / (r - x) = (1 - x / r)⁻¹ := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.scaledGeometric_closedForm")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.scaledGeometric_closedForm") (r := r) (x := x) (hr := hr) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.scaledGeometric_closedForm") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.scaledGeometric_closedForm") <;> assumption

#print axioms recovered_9
alias «helperForProposition_4_2_8_scaledFraction_eq_geometricClosedForm» := recovered_9

theorem recovered_10
    (r x : ℝ) (hr : 0 < r) (hx : |x| < r) :
    r / (r - x) = ∑' n : ℕ, x ^ n * (r⁻¹) ^ n := by
  first
  | exact _root_.ReasLib.scaledGeometricSeries_tsum
  | exact _root_.ReasLib.scaledGeometricSeries_tsum (r := r) (x := x) (hr := hr) (hx := hx)
  | solve | apply _root_.ReasLib.scaledGeometricSeries_tsum <;> assumption
  | solve | symm; apply _root_.ReasLib.scaledGeometricSeries_tsum <;> assumption

#print axioms recovered_10
alias «scaledGeometricSeries_tsum_eq_r_div_r_sub» := recovered_10

lemma recovered_11
    (r x : ℝ) (m n : ℕ) :
    ((Nat.factorial (n + m) : ℝ) /
        ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
      x ^ n * (r⁻¹) ^ (n + m) =
      (r⁻¹) ^ m * ((Nat.choose (n + m) m : ℝ) * (x / r) ^ n) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.scaledGeometric_factorialTerm")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.scaledGeometric_factorialTerm") (r := r) (x := x) (m := m) (n := n)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.scaledGeometric_factorialTerm") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.scaledGeometric_factorialTerm") <;> assumption

#print axioms recovered_11
alias «helperForProposition_4_2_9_factorialRatioTerm_eq_scaledChooseGeometricTerm» := recovered_11

lemma recovered_12
    (r x : ℝ) (m : ℕ) (hr : 0 < r) (hx : |x| < r) :
    r / (r - x) ^ (m + 1) = (r⁻¹) ^ m * (1 / (1 - x / r) ^ (m + 1)) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.scaledGeometric_higherClosedForm")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.scaledGeometric_higherClosedForm") (r := r) (x := x) (m := m) (hr := hr) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.scaledGeometric_higherClosedForm") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.scaledGeometric_higherClosedForm") <;> assumption

#print axioms recovered_12
alias «helperForProposition_4_2_9_lhs_eq_scaledClosedForm» := recovered_12

lemma recovered_13
    (r x : ℝ) (m : ℕ) (hr : 0 < r) (hx : |x| < r) :
    (∑' n : ℕ,
        ((Nat.factorial (n + m) : ℝ) /
            ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
          x ^ n * (r⁻¹) ^ (n + m)) =
      (r⁻¹) ^ m * (1 / (1 - x / r) ^ (m + 1)) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.scaledGeometric_tsum_closedForm")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.scaledGeometric_tsum_closedForm") (r := r) (x := x) (m := m) (hr := hr) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.scaledGeometric_tsum_closedForm") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.SpecificLimits.GeometricSeries.0.ReasLib.scaledGeometric_tsum_closedForm") <;> assumption

#print axioms recovered_13
alias «helperForProposition_4_2_9_tsum_targetTerm_eq_scaledClosedForm» := recovered_13

lemma recovered_14
    (r x : ℝ) (m : ℕ) (hr : 0 < r) (hx : |x| < r) :
    Summable
      (fun n : ℕ =>
        |((Nat.factorial (n + m) : ℝ) /
            ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
          x ^ n * (r⁻¹) ^ (n + m)|) := by
  first
  | exact _root_.ReasLib.summable_abs_scaledGeometricSeries
  | exact _root_.ReasLib.summable_abs_scaledGeometricSeries (r := r) (x := x) (m := m) (hr := hr) (hx := hx)
  | solve | apply _root_.ReasLib.summable_abs_scaledGeometricSeries <;> assumption
  | solve | symm; apply _root_.ReasLib.summable_abs_scaledGeometricSeries <;> assumption

#print axioms recovered_14
alias «helperForProposition_4_2_9_summable_abs_targetTerm» := recovered_14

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
  | exact _root_.scaledGeometricSeries_higherDerivative_tsum_and_absConvergence (r := r) (x := x) (m := m) (hr := hr) (hx := hx)
  | solve | apply _root_.scaledGeometricSeries_higherDerivative_tsum_and_absConvergence <;> assumption
  | solve | symm; apply _root_.scaledGeometricSeries_higherDerivative_tsum_and_absConvergence <;> assumption

#print axioms recovered_15
alias «scaledGeometricSeries_higherDerivative_tsum_and_absConvergence» := recovered_15

lemma recovered_16
    (b s : ℝ) (hs : 0 < s) :
    b - s < b + s := by
  linarith
#print axioms recovered_16
alias «helperForProposition_4_2_10_interval_left_right_strict» := recovered_16

lemma recovered_17
    (a0 b r s : ℝ) (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo (a0 - r) (a0 + r)) :
    (a0 - r ≤ b - s) ∧ (b + s ≤ a0 + r) := by
  exact
    (Set.Ioo_subset_Ioo_iff
      (helperForProposition_4_2_10_interval_left_right_strict b s hs)).1 hsub
#print axioms recovered_17
alias «helperForProposition_4_2_10_endpoint_bounds_of_Ioo_subset» := recovered_17

lemma recovered_18
    (a0 b r s : ℝ)
    (hleft : a0 - r ≤ b - s) (hright : b + s ≤ a0 + r) :
    |a0 - b| ≤ r - s := by
  first
  | exact _root_.Real.abs_sub_le_sub_of_endpoint_bounds
  | exact _root_.Real.abs_sub_le_sub_of_endpoint_bounds (a0 := a0) (b := b) (r := r) (s := s) (hleft := hleft) (hright := hright)
  | solve | apply _root_.Real.abs_sub_le_sub_of_endpoint_bounds <;> assumption
  | solve | symm; apply _root_.Real.abs_sub_le_sub_of_endpoint_bounds <;> assumption

#print axioms recovered_18
alias «helperForProposition_4_2_10_abs_le_radius_subradius» := recovered_18

lemma recovered_19
    (a0 b r s : ℝ) (habs : |a0 - b| ≤ r - s) (hs : 0 < s) :
    |a0 - b| < r := by
  have hrs : r - s < r := by
    linarith
  exact lt_of_le_of_lt habs hrs
#print axioms recovered_19
alias «helperForProposition_4_2_10_abs_lt_radius_of_subradius_bound» := recovered_19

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
  | exact _root_.center_distance_le_radius_subradius_of_interval_subset (E := E) (a := a) (f := f) (hanalytic := hanalytic) (r := r) (hr := hr) (c := c) (hI := hI) (hsummable := hsummable) (hpowerSeries := hpowerSeries) (b := b) (s := s) (hs := hs) (hsub := hsub)
  | solve | apply _root_.center_distance_le_radius_subradius_of_interval_subset <;> assumption
  | solve | symm; apply _root_.center_distance_le_radius_subradius_of_interval_subset <;> assumption

#print axioms recovered_20
alias «center_distance_le_radius_subradius_of_interval_subset» := recovered_20

lemma recovered_21
    (a r ε : ℝ) (hr : 0 < r) (hε0 : 0 < ε) (hεr : ε < r) :
    a + (r - ε) ∈ Set.Ioo (a - r) (a + r) := by
  refine Set.mem_Ioo.mpr ?_
  constructor <;> linarith
#print axioms recovered_21
alias «helperForProposition_4_2_11_subradius_point_mem_interval» := recovered_21

lemma recovered_22
    {E : Set ℝ} (a : E) {r ε : ℝ} (c : ℕ → ℝ)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hr : 0 < r) (hε0 : 0 < ε) (hεr : ε < r) :
    Summable (fun n : ℕ => c n * (r - ε) ^ n) := by
  first
  | exact _root_.ReasLib.summable_mul_pow_of_subradius
  | exact _root_.ReasLib.summable_mul_pow_of_subradius (E := E) (a := a) (r := r) (ε := ε) (c := c) (hsummable := hsummable) (hr := hr) (hε0 := hε0) (hεr := hεr)
  | solve | apply _root_.ReasLib.summable_mul_pow_of_subradius <;> assumption
  | solve | symm; apply _root_.ReasLib.summable_mul_pow_of_subradius <;> assumption

#print axioms recovered_22
alias «helperForProposition_4_2_11_summable_scaled_terms_at_subradius» := recovered_22

lemma recovered_23
    (u : ℕ → ℝ) (hu : Summable u) :
    ∃ B : ℝ, ∀ n : ℕ, |u n| ≤ B := by
  have hcauchy :
      CauchySeq (fun n : ℕ => Finset.sum (Finset.range n) (fun k => u k)) := by
    simpa using hu.hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨B, hB⟩ := exists_norm_le_of_cauchySeq (f := u) hcauchy
  refine ⟨B, ?_⟩
  intro n
  simpa [Real.norm_eq_abs] using hB n
#print axioms recovered_23
alias «helperForProposition_4_2_11_exists_abs_bound_of_summable» := recovered_23

lemma recovered_24
    (c : ℕ → ℝ) {ρ K : ℝ} (hρ : 0 < ρ)
    (hK : ∀ n : ℕ, |c n * ρ ^ n| ≤ K) :
    ∀ n : ℕ, |c n| ≤ K * (ρ⁻¹) ^ n := by
  first
  | exact _root_.ReasLib.abs_coeff_le_mul_inv_pow
  | exact _root_.ReasLib.abs_coeff_le_mul_inv_pow (c := c) (ρ := ρ) (K := K) (hρ := hρ) (hK := hK)
  | solve | apply _root_.ReasLib.abs_coeff_le_mul_inv_pow <;> assumption
  | solve | symm; apply _root_.ReasLib.abs_coeff_le_mul_inv_pow <;> assumption

#print axioms recovered_24
alias «helperForProposition_4_2_11_coeff_bound_from_scaled_bound» := recovered_24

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
  | exact _root_.powerSeries_coeff_norm_le_of_subradius (E := E) (a := a) (f := f) (hanalytic := hanalytic) (r := r) (hr := hr) (c := c) (hI := hI) (hsummable := hsummable) (hpowerSeries := hpowerSeries) (ε := ε) (hε0 := hε0) (hεr := hεr)
  | solve | apply _root_.powerSeries_coeff_norm_le_of_subradius <;> assumption
  | solve | symm; apply _root_.powerSeries_coeff_norm_le_of_subradius <;> assumption

#print axioms recovered_25
alias «powerSeries_coeff_norm_le_of_subradius» := recovered_25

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
alias «shifted_coeffSeries_absSummable_of_interval_subset» := recovered_26
end Section02
end Chap04



end Recovery_F_0c2d5503d2ec07eec22e1d46
