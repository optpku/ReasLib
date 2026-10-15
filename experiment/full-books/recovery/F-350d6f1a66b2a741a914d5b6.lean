import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section06
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_350d6f1a66b2a741a914d5b6



open scoped BigOperators Topology

section Chap02
section Section06

/-  The limsup of a nonnegative real sequence is nonnegative. -/

lemma recovered_0 {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    0 ≤ Filter.limsup u Filter.atTop := by
  first
  | exact _root_.limsup_nonneg_of_nonneg
  | solve | apply _root_.limsup_nonneg_of_nonneg <;> assumption

#print axioms recovered_0

lemma recovered_1 {a r : ℝ} {n : ℕ} (ha : 0 ≤ a) (hn : n ≠ 0)
    (h : Real.rpow a (1 / (n : ℝ)) ≤ r) :
    a ≤ r ^ n := by
  first
  | exact _root_.rpow_inv_natCast_le_pow
  | solve | apply _root_.rpow_inv_natCast_le_pow <;> assumption

#print axioms recovered_1

lemma recovered_2 {x : ℕ → ℝ} {L : ℝ}
    (hlimsup :
      Filter.limsup (fun n : ℕ => Real.rpow (|x (n + 1)|) (1 / (n + 1 : ℝ)))
        Filter.atTop = L) (hL : L < 1)
    (hbounded :
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ => Real.rpow (|x (n + 1)|) (1 / (n + 1 : ℝ)))) :
    Summable (fun n => ‖x (n + 1)‖) := by
  first
  | exact _root_.root_test_abs_converges
  | solve | apply _root_.root_test_abs_converges <;> assumption

#print axioms recovered_2

lemma recovered_3 {a r : ℝ} {n : ℕ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hn : n ≠ 0)
    (h : Real.rpow a (1 / (n : ℝ)) > r) :
    r ^ n < a := by
  first
  | exact _root_.rpow_inv_natCast_lt_pow
  | solve | apply _root_.rpow_inv_natCast_lt_pow <;> assumption

#print axioms recovered_3

lemma recovered_4 {x : ℕ → ℝ}
    (h : Filter.Tendsto x Filter.atTop (𝓝 0)) :
    ∀ᶠ n in Filter.atTop, |x n| < 1 := by
  first
  | exact _root_.tendsto_zero_eventually_abs_lt_one
  | solve | apply _root_.tendsto_zero_eventually_abs_lt_one <;> assumption

#print axioms recovered_4

lemma recovered_5 {x : ℕ → ℝ} {L : ℝ}
    (hlimsup :
      Filter.limsup (fun n : ℕ => Real.rpow (|x (n + 1)|) (1 / (n + 1 : ℝ)))
        Filter.atTop = L) (hL : 1 < L) :
    ¬ Summable (fun n => x (n + 1)) := by
  first
  | exact _root_.root_test_diverges
  | solve | apply _root_.root_test_diverges <;> assumption

#print axioms recovered_5

lemma recovered_6 {x : ℕ → ℝ}
    (hmono : Antitone fun n : ℕ => x (n + 1))
    (hpos : ∀ n : ℕ, 0 ≤ x (n + 1))
    (hlim : Filter.Tendsto (fun n : ℕ => x (n + 1)) Filter.atTop (𝓝 0)) :
    ∃ l,
      Filter.Tendsto (fun n : ℕ =>
        ∑ i ∈ Finset.range n, (-1 : ℝ) ^ (i + 1) * x (i + 1)) Filter.atTop (𝓝 l) := by
  first
  | exact _root_.alternating_series_converges
  | solve | apply _root_.alternating_series_converges <;> assumption

#print axioms recovered_6

lemma recovered_7 {x : ℕ → ℝ} {s : ℝ}
    (hs_abs : Summable fun n : ℕ => ‖x (n + 1)‖)
    (hs_sum : tsum (fun n : ℕ => x (n + 1)) = s) (σ : Equiv.Perm ℕ) :
    Summable (fun n : ℕ => x (σ n + 1)) ∧
      tsum (fun n : ℕ => x (σ n + 1)) = s := by
  first
  | exact _root_.absolute_convergence_rearrangement
  | solve | apply _root_.absolute_convergence_rearrangement <;> assumption

#print axioms recovered_7

theorem recovered_8 {a b : ℕ → ℝ}
    (ha : Summable a) (hb : Summable b)
    (habs : Summable (fun n => ‖a n‖) ∨ Summable (fun n => ‖b n‖)) :
    Summable
        (fun n : ℕ => (Finset.range (n + 1)).sum fun i => a i * b (n - i)) ∧
      tsum ((fun n : ℕ => (Finset.range (n + 1)).sum fun i => a i * b (n - i))) =
        tsum a * tsum b := by
  first
  | exact _root_.mertens_convolution
  | solve | apply _root_.mertens_convolution <;> assumption

#print axioms recovered_8

lemma recovered_9 :
    let a : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / Real.sqrt (n + 1)
    let c : ℕ → ℝ := fun n =>
      (Finset.range (n + 1)).sum fun i => a i * a (n - i)
    ¬ Summable c := by
  first
  | exact _root_.cauchy_product_conditional_diverges
  | solve | apply _root_.cauchy_product_conditional_diverges <;> assumption

#print axioms recovered_9

lemma recovered_10 (x : ℝ) :
    Summable (fun n : ℕ => ‖x ^ n / (Nat.factorial n : ℝ)‖) ∧
      tsum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) = Real.exp x := by
  first
  | exact _root_.exp_series_abs_convergent
  | solve | apply _root_.exp_series_abs_convergent <;> assumption

#print axioms recovered_10

lemma recovered_11 (x : ℝ) :
    (|x| < 1 →
        Summable (L := SummationFilter.conditional ℕ)
          (fun n : ℕ => x ^ (n + 1) / (n + 1)) ∧
          Summable (L := SummationFilter.conditional ℕ)
            (fun n : ℕ => ‖x ^ (n + 1) / (n + 1)‖)) ∧
      Summable (L := SummationFilter.conditional ℕ)
        (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n + 1)) ∧
      ¬ Summable (L := SummationFilter.unconditional ℕ)
          (fun n : ℕ => ‖(-1 : ℝ) ^ (n + 1) / (n + 1)‖) ∧
      ¬ Summable (L := SummationFilter.conditional ℕ)
          (fun n : ℕ => (1 : ℝ) ^ (n + 1) / (n + 1)) ∧
      (1 < |x| →
        ¬ Summable (L := SummationFilter.conditional ℕ)
            (fun n : ℕ => x ^ (n + 1) / (n + 1))) := by
  first
  | exact _root_.harmonic_power_series_behavior
  | solve | apply _root_.harmonic_power_series_behavior <;> assumption

#print axioms recovered_11

lemma recovered_12 :
    Summable (L := SummationFilter.conditional ℕ)
      (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n + 1)) ∧
      ¬ Summable (L := SummationFilter.unconditional ℕ)
        (fun n : ℕ => ‖(-1 : ℝ) ^ (n + 1) / (n + 1)‖) := by
  first
  | exact _root_.alternating_harmonic_conditional
  | solve | apply _root_.alternating_harmonic_conditional <;> assumption

#print axioms recovered_12

lemma recovered_13 {a : ℕ → ℝ}
    (hsum : Summable (L := SummationFilter.conditional ℕ) a)
    (_hnot_abs : ¬ Summable fun n => ‖a n‖) (L : ℝ)
    (hL : L = tsum (L := SummationFilter.conditional ℕ) a) :
    ∃ σ : Equiv.Perm ℕ,
      Summable (L := SummationFilter.conditional ℕ) (fun n => a (σ n)) ∧
        tsum (L := SummationFilter.conditional ℕ) (fun n => a (σ n)) = L := by
  first
  | exact _root_.exists_perm_tsum_eq_of_conditional
  | solve | apply _root_.exists_perm_tsum_eq_of_conditional <;> assumption

#print axioms recovered_13

theorem recovered_14 (L : ℝ)
    (hL :
      L = tsum (L := SummationFilter.conditional ℕ)
        (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n + 1))) :
    ∃ σ : Equiv.Perm ℕ,
      Summable (L := SummationFilter.conditional ℕ)
        (fun n : ℕ => (-1 : ℝ) ^ (σ n + 1) / (σ n + 1 : ℝ)) ∧
        tsum (L := SummationFilter.conditional ℕ)
          (fun n : ℕ => (-1 : ℝ) ^ (σ n + 1) / (σ n + 1 : ℝ)) = L := by
  first
  | exact _root_.alternating_harmonic_rearrangement_any
  | solve | apply _root_.alternating_harmonic_rearrangement_any <;> assumption

#print axioms recovered_14

lemma recovered_15 {x : ℝ} (hx : x ≠ 0) :
    ¬ Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (n + 1)) * x ^ (n + 1)) := by
  first
  | exact _root_.power_series_nn_pow_diverges
  | solve | apply _root_.power_series_nn_pow_diverges <;> assumption

#print axioms recovered_15

lemma recovered_16 {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    Real.rpow (c ^ n) (1 / (n + 1 : ℝ)) = Real.rpow c ((n : ℝ) / (n + 1)) := by
  first
  | exact _root_.rpow_pow_div_eq_rpow_const
  | solve | apply _root_.rpow_pow_div_eq_rpow_const <;> assumption

#print axioms recovered_16

lemma recovered_17 :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) Filter.atTop (𝓝 (1 : ℝ)) := by
  first
  | exact _root_.tendsto_nat_div_add_one
  | solve | apply _root_.tendsto_nat_div_add_one <;> assumption

#print axioms recovered_17

lemma recovered_18 {c : ℝ} (hc : 0 ≤ c) :
    Filter.Tendsto
      (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (c ^ n) (1 / (n + 1 : ℝ)))) Filter.atTop
      (𝓝 (ENNReal.ofReal c)) := by
  first
  | exact _root_.root_const_pow_tendsto_const
  | solve | apply _root_.root_const_pow_tendsto_const <;> assumption

#print axioms recovered_18

lemma recovered_19 {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    Filter.limsup (fun n : ℕ =>
      ENNReal.ofReal (Real.rpow (‖u n‖ * c ^ n) (1 / (n + 1 : ℝ))))
        Filter.atTop =
      ENNReal.ofReal c *
        Filter.limsup (fun n : ℕ =>
          ENNReal.ofReal (Real.rpow (‖u n‖) (1 / (n + 1 : ℝ)))) Filter.atTop := by
  first
  | exact _root_.limsup_mul_const_rpow
  | solve | apply _root_.limsup_mul_const_rpow <;> assumption

#print axioms recovered_19

lemma recovered_20 {a : ℕ → ℝ} {x x0 : ℝ} :
    Filter.limsup (fun n : ℕ =>
      ENNReal.ofReal
        (Real.rpow (‖a n * (x - x0) ^ n‖) (1 / (n + 1 : ℝ)))) Filter.atTop =
      ENNReal.ofReal (|x - x0|) *
        Filter.limsup (fun n : ℕ =>
          ENNReal.ofReal (Real.rpow (‖a n‖) (1 / (n + 1 : ℝ)))) Filter.atTop := by
  first
  | exact _root_.limsup_scaled_power_series
  | solve | apply _root_.limsup_scaled_power_series <;> assumption

#print axioms recovered_20

lemma recovered_21 {a : ℕ → ℝ} {x x0 : ℝ} {R : ENNReal}
    (hR :
      Filter.limsup (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (‖a n‖) (1 / (n + 1 : ℝ)))) Filter.atTop = R)
    (hfin : R ≠ ⊤) :
    Filter.limsup (fun n : ℕ =>
      Real.rpow (‖a n * (x - x0) ^ n‖) (1 / (n + 1 : ℝ))) Filter.atTop =
      ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R) := by
  first
  | exact _root_.limsup_scaled_real
  | solve | apply _root_.limsup_scaled_real <;> assumption

#print axioms recovered_21

lemma recovered_22 {b : ℕ → ℝ} (hsum : Summable b) :
    Filter.limsup (fun n : ℕ => ENNReal.ofReal (‖b n‖)) Filter.atTop ≠ ⊤ := by
  first
  | exact _root_.summable_limsup_ne_top
  | solve | apply _root_.summable_limsup_ne_top <;> assumption

#print axioms recovered_22

lemma recovered_23 {b : ℕ → ℝ}
    (h :
      Filter.limsup (fun n : ℕ => ENNReal.ofReal (‖b n‖)) Filter.atTop = ⊤) :
    ¬ Summable b := by
  first
  | exact _root_.limsup_infinite_not_summable
  | solve | apply _root_.limsup_infinite_not_summable <;> assumption

#print axioms recovered_23

lemma recovered_24 {R : ENNReal} {x x0 : ℝ}
    (hpos : R ≠ 0) (hfin : R ≠ ⊤) (hx : |x - x0| < (ENNReal.toReal R)⁻¹) :
    ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R) < 1 := by
  first
  | exact _root_.abs_mul_toReal_lt_one
  | solve | apply _root_.abs_mul_toReal_lt_one <;> assumption

#print axioms recovered_24

lemma recovered_25 {R : ENNReal} {x x0 : ℝ}
    (hpos : R ≠ 0) (hfin : R ≠ ⊤) (hx : (ENNReal.toReal R)⁻¹ < |x - x0|) :
    (1 : ℝ) < ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R) := by
  first
  | exact _root_.abs_mul_toReal_gt_one
  | solve | apply _root_.abs_mul_toReal_gt_one <;> assumption

#print axioms recovered_25

theorem recovered_26 {a : ℕ → ℝ} {x0 : ℝ} {R : ENNReal}
    (hR :
      Filter.limsup (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (‖a n‖) (1 / (n + 1 : ℝ)))) Filter.atTop = R) :
    (R = ⊤ →
      ∀ x : ℝ, x ≠ x0 → ¬ Summable fun n : ℕ => a n * (x - x0) ^ n) ∧
    (R = 0 →
      ∀ x : ℝ, Summable fun n : ℕ => ‖a n * (x - x0) ^ n‖) ∧
    (R ≠ 0 → R ≠ ⊤ →
      let ρ : ℝ := (ENNReal.toReal R)⁻¹;
      (∀ x : ℝ, |x - x0| < ρ →
        Summable fun n : ℕ => ‖a n * (x - x0) ^ n‖) ∧
      (∀ x : ℝ, ρ < |x - x0| →
        ¬ Summable fun n : ℕ => a n * (x - x0) ^ n)) := by
  first
  | exact _root_.power_series_radius_by_limsup
  | solve | apply _root_.power_series_radius_by_limsup <;> assumption

#print axioms recovered_26

theorem recovered_27 {a : ℕ → ℝ} {x0 : ℝ}
    (hconv : ∃ x : ℝ, Summable fun n : ℕ => a n * (x - x0) ^ n) :
    (∀ x : ℝ, Summable fun n : ℕ => ‖a n * (x - x0) ^ n‖) ∨
      ∃ ρ : ℝ,
        0 ≤ ρ ∧
          (∀ x : ℝ, |x - x0| < ρ →
            Summable fun n : ℕ => ‖a n * (x - x0) ^ n‖) ∧
          (∀ x : ℝ, ρ < |x - x0| →
            ¬ Summable fun n : ℕ => a n * (x - x0) ^ n) := by
  first
  | exact _root_.power_series_real_radius
  | solve | apply _root_.power_series_real_radius <;> assumption

#print axioms recovered_27

theorem recovered_28
    {a b : ℕ → ℝ} {x x0 ρ α : ℝ}
    (hρ : 0 < ρ)
    (ha : ∀ x : ℝ, |x - x0| < ρ → Summable fun n : ℕ => a n * (x - x0) ^ n)
    (hb : ∀ x : ℝ, |x - x0| < ρ → Summable fun n : ℕ => b n * (x - x0) ^ n)
    (hx : |x - x0| < ρ) :
    (tsum (fun n : ℕ => a n * (x - x0) ^ n) +
        tsum (fun n : ℕ => b n * (x - x0) ^ n) =
      tsum (fun n : ℕ => (a n + b n) * (x - x0) ^ n)) ∧
    (tsum (fun n : ℕ => α * a n * (x - x0) ^ n) =
      tsum (fun n : ℕ => α * (a n * (x - x0) ^ n))) ∧
    (let c : ℕ → ℝ := fun n =>
        (Finset.range (n + 1)).sum fun i => a i * b (n - i);
      tsum (fun n : ℕ => a n * (x - x0) ^ n) *
          tsum (fun n : ℕ => b n * (x - x0) ^ n) =
        tsum (fun n : ℕ => c n * (x - x0) ^ n)) := by
  first
  | exact _root_.power_series_algebra
  | solve | apply _root_.power_series_algebra <;> assumption

#print axioms recovered_28

lemma recovered_29 :
    (∀ x : ℝ, |x| < 1 →
      Summable (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)) ∧
        tsum (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)) =
          x / (1 + 2 * x + x ^ 2)) ∧
    (∀ x : ℝ, 1 < |x| →
      ¬ Summable (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1))) := by
  first
  | exact _root_.x_over_square_power_series
  | solve | apply _root_.x_over_square_power_series <;> assumption

#print axioms recovered_29
end Section06
end Chap02



end Recovery_F_350d6f1a66b2a741a914d5b6
