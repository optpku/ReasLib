/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convergence.RRate
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Root rates from a two-step product estimate

The golden ratio is the characteristic root of the recurrence for the exponents
in a product majorant. This estimate allows zero errors and a local recurrence.
-/

public section

open Filter Topology

/-- For a local error estimate by the product of two successive errors, all sufficiently
small initial pairs stay in the prescribed ball and converge with root order at least the
golden ratio. The multiplier need not be optimal or bounded away from zero. -/
theorem exists_radius_rRate_goldenRatio_of_twoStepProduct
    {E : Type*} [NormedAddCommGroup E] (z : E) {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∃ δ > 0, ∀ x : ℕ → E, ‖x 0 - z‖ < δ → ‖x 1 - z‖ < δ →
      (∀ k, ‖x k - z‖ < r → ‖x (k + 1) - z‖ < r →
        ‖x (k + 2) - z‖ ≤ C * ‖x k - z‖ * ‖x (k + 1) - z‖) →
      (∀ n, ‖x n - z‖ < r) ∧ Tendsto x atTop (𝓝 z) ∧
        rRate (.ofGtOne Real.goldenRatio Real.one_lt_goldenRatio) x z < 1 := by
  let p := Real.goldenRatio
  have hp : 1 < p := Real.one_lt_goldenRatio
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let b := (1 : ℝ) / 2
  have hb : 0 < b := by norm_num [b]
  have hb1 : b < 1 := by norm_num [b]
  let K := max (max 1 C) (1 / r + 1)
  have hK1 : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK : 0 < K := zero_lt_one.trans_le hK1
  have hCK : C ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hrK : 1 < K * r := (div_lt_iff₀ hr).mp
    (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
  refine ⟨b ^ (p ^ 2 : ℝ) / K, by positivity, ?_⟩
  intro x h0 h1 hrec
  have stay (n : ℕ) (hn : K * ‖x n - z‖ ≤ b ^ (p ^ (n + 1) : ℝ)) : ‖x n - z‖ < r := by
    apply lt_of_mul_lt_mul_left _ hK.le
    exact lt_of_le_of_lt (hn.trans (Real.rpow_le_one hb.le hb1.le (by positivity))) hrK
  have aux (n : ℕ) : K * ‖x n - z‖ ≤ b ^ (p ^ (n + 1) : ℝ) := by
    induction n using Nat.twoStepInduction with
    | zero =>
      rw [mul_comm]
      exact ((lt_div_iff₀ hK).mp h0).le.trans
        (Real.rpow_le_rpow_of_exponent_ge hb hb1.le (pow_le_pow_right₀ hp.le (by decide)))
    | one =>
      rw [mul_comm]
      exact ((lt_div_iff₀ hK).mp h1).le
    | more k ih ih' =>
      have hpow : p ^ (k + 2 + 1) = p ^ (k + 1) + p ^ (k + 1 + 1) :=
        sub_eq_iff_eq_add.mp (Real.goldenRatio_pow_sub_goldenRatio_pow (k + 1))
      rw [hpow, Real.rpow_add hb]
      calc
        _ ≤ K * (K * ‖x k - z‖ * ‖x (k + 1) - z‖) := by
          have h := hrec k (stay _ ih) (stay _ ih')
          exact mul_le_mul_of_nonneg_left (h.trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK (norm_nonneg _))
              (norm_nonneg _))) hK.le
        _ = K * ‖x k - z‖ * (K * ‖x (k + 1) - z‖) := by ring
        _ ≤ _ := mul_le_mul ih ih' (by positivity) (by positivity)
  have major (n : ℕ) : ‖x n - z‖ ≤ b ^ (p ^ (n + 1) : ℝ) :=
    (le_mul_of_one_le_left (norm_nonneg _) hK1).trans (aux n)
  refine ⟨fun n => stay _ (aux n), tendsto_iff_norm_sub_tendsto_zero.mpr ?_, ?_⟩
  · apply squeeze_zero (fun _ => norm_nonneg _) major
    exact (tendsto_rpow_atTop_of_base_lt_one b (by norm_num [b]) hb1).comp
      ((tendsto_pow_atTop_atTop_of_one_lt hp).comp (tendsto_add_atTop_nat 1))
  · rw [rRate_eq_limsup]
    refine lt_of_le_of_lt (limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => Real.rpow_nonneg (norm_nonneg _) _))
      (Eventually.of_forall ?_)) hb1
    intro n
    simp only [rRateExponent_eq, RRateOrder.ofGtOne, ne_of_gt Real.one_lt_goldenRatio, if_false]
    calc
      _ ≤ (b ^ (p ^ (n + 1) : ℝ)) ^ (1 / p ^ (n + 1) : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) (major n) (by positivity)
      _ = b := by rw [← Real.rpow_mul hb.le, mul_one_div_cancel (by positivity), Real.rpow_one]
