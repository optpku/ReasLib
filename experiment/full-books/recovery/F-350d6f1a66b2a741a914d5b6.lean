import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section06
import ReasLib.Analysis.Analytic.RealPowerSeries
import ReasLib.Analysis.Order.LiminfLimsup
import ReasLib.Analysis.Series.CauchyProduct
import ReasLib.Analysis.Series.RootTest
import ReasLib.Analysis.SpecialFunctions.AlternatingHarmonic
import ReasLib.Analysis.SpecialFunctions.LogSeries
import ReasLib.Analysis.SpecialFunctions.Pow
import ReasLib.Analysis.SpecificLimits.GeometricSeries
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_350d6f1a66b2a741a914d5b6

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



open scoped BigOperators Topology

section Chap02
section Section06

                                                                

lemma recovered_0 {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    0 ≤ Filter.limsup u Filter.atTop := by
  first
  | exact _root_.limsup_nonneg_of_nonneg
  | exact _root_.limsup_nonneg_of_nonneg (u := u) (hu := hu)
  | solve | apply _root_.limsup_nonneg_of_nonneg <;> assumption
  | solve | symm; apply _root_.limsup_nonneg_of_nonneg <;> assumption

#print axioms recovered_0
alias «limsup_nonneg_of_nonneg» := recovered_0

lemma recovered_1 {a r : ℝ} {n : ℕ} (ha : 0 ≤ a) (hn : n ≠ 0)
    (h : Real.rpow a (1 / (n : ℝ)) ≤ r) :
    a ≤ r ^ n := by
  have hpow :
      (Real.rpow a (1 / (n : ℝ))) ^ (n : ℝ) ≤ r ^ (n : ℝ) := by
    refine Real.rpow_le_rpow ?_ h ?_
    · exact Real.rpow_nonneg ha _
    · exact_mod_cast (Nat.zero_le n)
  have hpow' :
      (Real.rpow a (1 / (n : ℝ))) ^ n ≤ r ^ n := by
    simpa [Real.rpow_natCast] using hpow
  have hpow'' :
      (Real.rpow a (1 / (n : ℝ))) ^ n = a := by
    simpa [one_div] using (Real.rpow_inv_natCast_pow ha hn)
  calc
    a = (Real.rpow a (1 / (n : ℝ))) ^ n := by
      simpa using hpow''.symm
    _ ≤ r ^ n := hpow'

#print axioms recovered_1
alias «rpow_inv_natCast_le_pow» := recovered_1

lemma recovered_2 {x : ℕ → ℝ} {L : ℝ}
    (hlimsup :
      Filter.limsup (fun n : ℕ => Real.rpow (|x (n + 1)|) (1 / (n + 1 : ℝ)))
        Filter.atTop = L) (hL : L < 1)
    (hbounded :
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ => Real.rpow (|x (n + 1)|) (1 / (n + 1 : ℝ)))) :
    Summable (fun n => ‖x (n + 1)‖) := by
  first
  | exact _root_.Real.root_test_abs_converges
  | exact _root_.Real.root_test_abs_converges (x := x) (L := L) (hlimsup := hlimsup) (hL := hL) (hbounded := hbounded)
  | solve | apply _root_.Real.root_test_abs_converges <;> assumption
  | solve | symm; apply _root_.Real.root_test_abs_converges <;> assumption

#print axioms recovered_2
alias «root_test_abs_converges» := recovered_2

lemma recovered_3 {a r : ℝ} {n : ℕ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hn : n ≠ 0)
    (h : Real.rpow a (1 / (n : ℝ)) > r) :
    r ^ n < a := by
  have hpow :
      r ^ n < (Real.rpow a (1 / (n : ℝ))) ^ n := by
    have h' : r < Real.rpow a (1 / (n : ℝ)) := by
      simpa [gt_iff_lt] using h
    exact pow_lt_pow_left₀ h' hr hn
  have hpow' :
      (Real.rpow a (1 / (n : ℝ))) ^ n = a := by
    simpa [one_div] using (Real.rpow_inv_natCast_pow (x := a) (n := n) ha hn)
  calc
    r ^ n < (Real.rpow a (1 / (n : ℝ))) ^ n := hpow
    _ = a := hpow'

#print axioms recovered_3
alias «rpow_inv_natCast_lt_pow» := recovered_3

lemma recovered_4 {x : ℕ → ℝ}
    (h : Filter.Tendsto x Filter.atTop (𝓝 0)) :
    ∀ᶠ n in Filter.atTop, |x n| < 1 := by
  have hball : Metric.ball (0 : ℝ) 1 ∈ (𝓝 (0 : ℝ)) := by
    simpa using (Metric.ball_mem_nhds (x := (0 : ℝ)) (ε := 1) (by norm_num))
  have hball' : ∀ᶠ n in Filter.atTop, x n ∈ Metric.ball (0 : ℝ) 1 :=
    h.eventually_mem hball
  filter_upwards [hball'] with n hn
  have : dist (x n) 0 < (1 : ℝ) := by
    simpa [Metric.mem_ball] using hn
  simpa [Real.dist_eq] using this

#print axioms recovered_4
alias «tendsto_zero_eventually_abs_lt_one» := recovered_4

lemma recovered_5 {x : ℕ → ℝ} {L : ℝ}
    (hlimsup :
      Filter.limsup (fun n : ℕ => Real.rpow (|x (n + 1)|) (1 / (n + 1 : ℝ)))
        Filter.atTop = L) (hL : 1 < L) :
    ¬ Summable (fun n => x (n + 1)) := by
  first
  | exact _root_.Real.root_test_diverges
  | exact _root_.Real.root_test_diverges (x := x) (L := L) (hlimsup := hlimsup) (hL := hL)
  | solve | apply _root_.Real.root_test_diverges <;> assumption
  | solve | symm; apply _root_.Real.root_test_diverges <;> assumption

#print axioms recovered_5
alias «root_test_diverges» := recovered_5

lemma recovered_6 {x : ℕ → ℝ}
    (hmono : Antitone fun n : ℕ => x (n + 1))
    (hpos : ∀ n : ℕ, 0 ≤ x (n + 1))
    (hlim : Filter.Tendsto (fun n : ℕ => x (n + 1)) Filter.atTop (𝓝 0)) :
    ∃ l,
      Filter.Tendsto (fun n : ℕ =>
        ∑ i ∈ Finset.range n, (-1 : ℝ) ^ (i + 1) * x (i + 1)) Filter.atTop (𝓝 l) := by
  first
  | exact _root_.alternating_series_converges
  | exact _root_.alternating_series_converges (x := x) (hmono := hmono) (hpos := hpos) (hlim := hlim)
  | solve | apply _root_.alternating_series_converges <;> assumption
  | solve | symm; apply _root_.alternating_series_converges <;> assumption

#print axioms recovered_6
alias «alternating_series_converges» := recovered_6

lemma recovered_7 {x : ℕ → ℝ} {s : ℝ}
    (hs_abs : Summable fun n : ℕ => ‖x (n + 1)‖)
    (hs_sum : tsum (fun n : ℕ => x (n + 1)) = s) (σ : Equiv.Perm ℕ) :
    Summable (fun n : ℕ => x (σ n + 1)) ∧
      tsum (fun n : ℕ => x (σ n + 1)) = s := by
  first
  | exact _root_.absolute_convergence_rearrangement
  | exact _root_.absolute_convergence_rearrangement (x := x) (s := s) (hs_abs := hs_abs) (hs_sum := hs_sum) (σ := σ)
  | solve | apply _root_.absolute_convergence_rearrangement <;> assumption
  | solve | symm; apply _root_.absolute_convergence_rearrangement <;> assumption

#print axioms recovered_7
alias «absolute_convergence_rearrangement» := recovered_7

theorem recovered_8 {a b : ℕ → ℝ}
    (ha : Summable a) (hb : Summable b)
    (habs : Summable (fun n => ‖a n‖) ∨ Summable (fun n => ‖b n‖)) :
    Summable
        (fun n : ℕ => (Finset.range (n + 1)).sum fun i => a i * b (n - i)) ∧
      tsum ((fun n : ℕ => (Finset.range (n + 1)).sum fun i => a i * b (n - i))) =
        tsum a * tsum b := by
  first
  | exact _root_.mertens_convolution
  | exact _root_.mertens_convolution (a := a) (b := b) (ha := ha) (hb := hb) (habs := habs)
  | solve | apply _root_.mertens_convolution <;> assumption
  | solve | symm; apply _root_.mertens_convolution <;> assumption

#print axioms recovered_8
alias «mertens_convolution» := recovered_8

lemma recovered_9 :
    let a : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / Real.sqrt (n + 1)
    let c : ℕ → ℝ := fun n =>
      (Finset.range (n + 1)).sum fun i => a i * a (n - i)
    ¬ Summable c := by
  first
  | exact _root_.Real.cauchy_product_conditional_diverges
  | solve | apply _root_.Real.cauchy_product_conditional_diverges <;> assumption
  | solve | symm; apply _root_.Real.cauchy_product_conditional_diverges <;> assumption

#print axioms recovered_9
alias «cauchy_product_conditional_diverges» := recovered_9

lemma recovered_10 (x : ℝ) :
    Summable (fun n : ℕ => ‖x ^ n / (Nat.factorial n : ℝ)‖) ∧
      tsum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) = Real.exp x := by
  first
  | exact _root_.exp_series_abs_convergent
  | exact _root_.exp_series_abs_convergent (x := x)
  | solve | apply _root_.exp_series_abs_convergent <;> assumption
  | solve | symm; apply _root_.exp_series_abs_convergent <;> assumption

#print axioms recovered_10
alias «exp_series_abs_convergent» := recovered_10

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
  | exact _root_.Real.harmonic_power_series_behavior
  | exact _root_.Real.harmonic_power_series_behavior (x := x)
  | solve | apply _root_.Real.harmonic_power_series_behavior <;> assumption
  | solve | symm; apply _root_.Real.harmonic_power_series_behavior <;> assumption

#print axioms recovered_11
alias «harmonic_power_series_behavior» := recovered_11

lemma recovered_12 :
    Summable (L := SummationFilter.conditional ℕ)
      (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n + 1)) ∧
      ¬ Summable (L := SummationFilter.unconditional ℕ)
        (fun n : ℕ => ‖(-1 : ℝ) ^ (n + 1) / (n + 1)‖) := by
  first
  | exact _root_.Real.alternating_harmonic_conditional
  | solve | apply _root_.Real.alternating_harmonic_conditional <;> assumption
  | solve | symm; apply _root_.Real.alternating_harmonic_conditional <;> assumption

#print axioms recovered_12
alias «alternating_harmonic_conditional» := recovered_12

lemma recovered_13 {a : ℕ → ℝ}
    (hsum : Summable (L := SummationFilter.conditional ℕ) a)
    (_hnot_abs : ¬ Summable fun n => ‖a n‖) (L : ℝ)
    (hL : L = tsum (L := SummationFilter.conditional ℕ) a) :
    ∃ σ : Equiv.Perm ℕ,
      Summable (L := SummationFilter.conditional ℕ) (fun n => a (σ n)) ∧
        tsum (L := SummationFilter.conditional ℕ) (fun n => a (σ n)) = L := by
  first
  | exact (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section06.0.exists_perm_tsum_eq_of_conditional")
  | exact (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section06.0.exists_perm_tsum_eq_of_conditional") (a := a) (hsum := hsum) (_hnot_abs := _hnot_abs) (L := L) (hL := hL)
  | solve | apply (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section06.0.exists_perm_tsum_eq_of_conditional") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section06.0.exists_perm_tsum_eq_of_conditional") <;> assumption

#print axioms recovered_13
alias «exists_perm_tsum_eq_of_conditional» := recovered_13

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
  | exact _root_.alternating_harmonic_rearrangement_any (L := L) (hL := hL)
  | solve | apply _root_.alternating_harmonic_rearrangement_any <;> assumption
  | solve | symm; apply _root_.alternating_harmonic_rearrangement_any <;> assumption

#print axioms recovered_14
alias «alternating_harmonic_rearrangement_any» := recovered_14

lemma recovered_15 {x : ℝ} (hx : x ≠ 0) :
    ¬ Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (n + 1)) * x ^ (n + 1)) := by
  first
  | exact _root_.Real.power_series_nn_pow_diverges
  | exact _root_.Real.power_series_nn_pow_diverges (x := x) (hx := hx)
  | solve | apply _root_.Real.power_series_nn_pow_diverges <;> assumption
  | solve | symm; apply _root_.Real.power_series_nn_pow_diverges <;> assumption

#print axioms recovered_15
alias «power_series_nn_pow_diverges» := recovered_15

lemma recovered_16 {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    Real.rpow (c ^ n) (1 / (n + 1 : ℝ)) = Real.rpow c ((n : ℝ) / (n + 1)) := by
  have h := (Real.rpow_natCast_mul hc n (1 / (n + 1 : ℝ)))
  simpa [Real.rpow_eq_pow, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h.symm

#print axioms recovered_16
alias «rpow_pow_div_eq_rpow_const» := recovered_16

lemma recovered_17 :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) Filter.atTop (𝓝 (1 : ℝ)) := by
  first
  | exact _root_.tendsto_natCast_div_add_atTop
  | solve | apply _root_.tendsto_natCast_div_add_atTop <;> assumption
  | solve | symm; apply _root_.tendsto_natCast_div_add_atTop <;> assumption

#print axioms recovered_17
alias «tendsto_nat_div_add_one» := recovered_17

lemma recovered_18 {c : ℝ} (hc : 0 ≤ c) :
    Filter.Tendsto
      (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (c ^ n) (1 / (n + 1 : ℝ)))) Filter.atTop
      (𝓝 (ENNReal.ofReal c)) := by
  first
  | exact _root_.Real.root_const_pow_tendsto_const
  | exact _root_.Real.root_const_pow_tendsto_const (c := c) (hc := hc)
  | solve | apply _root_.Real.root_const_pow_tendsto_const <;> assumption
  | solve | symm; apply _root_.Real.root_const_pow_tendsto_const <;> assumption

#print axioms recovered_18
alias «root_const_pow_tendsto_const» := recovered_18

lemma recovered_19 {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    Filter.limsup (fun n : ℕ =>
      ENNReal.ofReal (Real.rpow (‖u n‖ * c ^ n) (1 / (n + 1 : ℝ))))
        Filter.atTop =
      ENNReal.ofReal c *
        Filter.limsup (fun n : ℕ =>
          ENNReal.ofReal (Real.rpow (‖u n‖) (1 / (n + 1 : ℝ)))) Filter.atTop := by
  first
  | exact _root_.Real.limsup_mul_const_rpow
  | exact _root_.Real.limsup_mul_const_rpow (u := u) (c := c) (hc := hc)
  | solve | apply _root_.Real.limsup_mul_const_rpow <;> assumption
  | solve | symm; apply _root_.Real.limsup_mul_const_rpow <;> assumption

#print axioms recovered_19
alias «limsup_mul_const_rpow» := recovered_19

lemma recovered_20 {a : ℕ → ℝ} {x x0 : ℝ} :
    Filter.limsup (fun n : ℕ =>
      ENNReal.ofReal
        (Real.rpow (‖a n * (x - x0) ^ n‖) (1 / (n + 1 : ℝ)))) Filter.atTop =
      ENNReal.ofReal (|x - x0|) *
        Filter.limsup (fun n : ℕ =>
          ENNReal.ofReal (Real.rpow (‖a n‖) (1 / (n + 1 : ℝ)))) Filter.atTop := by
  first
  | exact _root_.Real.limsup_scaled_power_series
  | exact _root_.Real.limsup_scaled_power_series (a := a) (x := x) (x0 := x0)
  | solve | apply _root_.Real.limsup_scaled_power_series <;> assumption
  | solve | symm; apply _root_.Real.limsup_scaled_power_series <;> assumption

#print axioms recovered_20
alias «limsup_scaled_power_series» := recovered_20

lemma recovered_21 {a : ℕ → ℝ} {x x0 : ℝ} {R : ENNReal}
    (hR :
      Filter.limsup (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (‖a n‖) (1 / (n + 1 : ℝ)))) Filter.atTop = R)
    (hfin : R ≠ ⊤) :
    Filter.limsup (fun n : ℕ =>
      Real.rpow (‖a n * (x - x0) ^ n‖) (1 / (n + 1 : ℝ))) Filter.atTop =
      ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R) := by
  first
  | exact _root_.Real.limsup_scaled_real
  | exact _root_.Real.limsup_scaled_real (a := a) (x := x) (x0 := x0) (R := R) (hR := hR) (hfin := hfin)
  | solve | apply _root_.Real.limsup_scaled_real <;> assumption
  | solve | symm; apply _root_.Real.limsup_scaled_real <;> assumption

#print axioms recovered_21
alias «limsup_scaled_real» := recovered_21

lemma recovered_22 {b : ℕ → ℝ} (hsum : Summable b) :
    Filter.limsup (fun n : ℕ => ENNReal.ofReal (‖b n‖)) Filter.atTop ≠ ⊤ := by
  first
  | exact _root_.Real.summable_limsup_ne_top
  | exact _root_.Real.summable_limsup_ne_top (b := b) (hsum := hsum)
  | solve | apply _root_.Real.summable_limsup_ne_top <;> assumption
  | solve | symm; apply _root_.Real.summable_limsup_ne_top <;> assumption

#print axioms recovered_22
alias «summable_limsup_ne_top» := recovered_22

lemma recovered_23 {b : ℕ → ℝ}
    (h :
      Filter.limsup (fun n : ℕ => ENNReal.ofReal (‖b n‖)) Filter.atTop = ⊤) :
    ¬ Summable b := by
  first
  | exact _root_.Real.limsup_infinite_not_summable
  | exact _root_.Real.limsup_infinite_not_summable (b := b) (h := h)
  | solve | apply _root_.Real.limsup_infinite_not_summable <;> assumption
  | solve | symm; apply _root_.Real.limsup_infinite_not_summable <;> assumption

#print axioms recovered_23
alias «limsup_infinite_not_summable» := recovered_23

lemma recovered_24 {R : ENNReal} {x x0 : ℝ}
    (hpos : R ≠ 0) (hfin : R ≠ ⊤) (hx : |x - x0| < (ENNReal.toReal R)⁻¹) :
    ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R) < 1 := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.RealPowerSeries.0.Real.abs_mul_toReal_lt_one")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.RealPowerSeries.0.Real.abs_mul_toReal_lt_one") (R := R) (x := x) (x0 := x0) (hpos := hpos) (hfin := hfin) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.RealPowerSeries.0.Real.abs_mul_toReal_lt_one") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.RealPowerSeries.0.Real.abs_mul_toReal_lt_one") <;> assumption

#print axioms recovered_24
alias «abs_mul_toReal_lt_one» := recovered_24

lemma recovered_25 {R : ENNReal} {x x0 : ℝ}
    (hpos : R ≠ 0) (hfin : R ≠ ⊤) (hx : (ENNReal.toReal R)⁻¹ < |x - x0|) :
    (1 : ℝ) < ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.RealPowerSeries.0.Real.abs_mul_toReal_gt_one")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.RealPowerSeries.0.Real.abs_mul_toReal_gt_one") (R := R) (x := x) (x0 := x0) (hpos := hpos) (hfin := hfin) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.RealPowerSeries.0.Real.abs_mul_toReal_gt_one") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Analytic.RealPowerSeries.0.Real.abs_mul_toReal_gt_one") <;> assumption

#print axioms recovered_25
alias «abs_mul_toReal_gt_one» := recovered_25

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
  | exact _root_.Real.power_series_radius_by_limsup
  | exact _root_.Real.power_series_radius_by_limsup (a := a) (x0 := x0) (R := R) (hR := hR)
  | solve | apply _root_.Real.power_series_radius_by_limsup <;> assumption
  | solve | symm; apply _root_.Real.power_series_radius_by_limsup <;> assumption

#print axioms recovered_26
alias «power_series_radius_by_limsup» := recovered_26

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
  | exact _root_.Real.power_series_real_radius
  | exact _root_.Real.power_series_real_radius (a := a) (x0 := x0) (hconv := hconv)
  | solve | apply _root_.Real.power_series_real_radius <;> assumption
  | solve | symm; apply _root_.Real.power_series_real_radius <;> assumption

#print axioms recovered_27
alias «power_series_real_radius» := recovered_27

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
  | exact _root_.Real.power_series_algebra
  | exact _root_.Real.power_series_algebra (a := a) (b := b) (x := x) (x0 := x0) (ρ := ρ) (α := α) (hρ := hρ) (ha := ha) (hb := hb) (hx := hx)
  | solve | apply _root_.Real.power_series_algebra <;> assumption
  | solve | symm; apply _root_.Real.power_series_algebra <;> assumption

#print axioms recovered_28
alias «power_series_algebra» := recovered_28

lemma recovered_29 :
    (∀ x : ℝ, |x| < 1 →
      Summable (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)) ∧
        tsum (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)) =
          x / (1 + 2 * x + x ^ 2)) ∧
    (∀ x : ℝ, 1 < |x| →
      ¬ Summable (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1))) := by
  first
  | exact _root_.ReasLib.x_over_square_power_series
  | solve | apply _root_.ReasLib.x_over_square_power_series <;> assumption
  | solve | symm; apply _root_.ReasLib.x_over_square_power_series <;> assumption

#print axioms recovered_29
alias «x_over_square_power_series» := recovered_29
end Section06
end Chap02



end Recovery_F_350d6f1a66b2a741a914d5b6
