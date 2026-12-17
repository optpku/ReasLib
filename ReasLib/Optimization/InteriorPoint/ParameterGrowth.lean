/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, Sections 5.3–5.4.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First crossing for a growing penalty

The count starts at the initial point. In particular, zero steps suffice when
the threshold is at or below the initial value.
-/

public section

namespace InteriorPoint

/-- A multiplicative increase by a factor of at least `1 + δ` reaches
the threshold within `⌈(1 + δ⁻¹) log H⌉₊` steps from one. -/
theorem exists_first_crossing_of_growth {t : ℕ → ℝ} {δ H : ℝ}
    (ht : t 0 = 1) (hd : 0 < δ)
    (hstep : ∀ k, t k * (1 + δ) ≤ t (k+1)) (hH : 0 < H) :
    ∃ N : ℕ, (∀ k < N, t k < H) ∧ H ≤ t N ∧
      N ≤ ⌈(1 + δ⁻¹) * Real.log H⌉₊ := by
  classical
  let B := ⌈(1 + δ⁻¹) * Real.log H⌉₊
  have hpos : 0 < 1 + δ := by positivity
  have hlog : (1 + δ⁻¹)⁻¹ ≤ Real.log (1 + δ) := by
    rw [show (1 + δ⁻¹)⁻¹ = 1 - (1 + δ)⁻¹ by field_simp; ring]
    exact Real.one_sub_inv_le_log_of_pos hpos
  have hpow (i : ℕ) : (1 + δ) ^ i ≤ t i := by
    induction i with
    | zero => simp [ht]
    | succ i ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih hpos.le).trans (hstep i)
  have hB : H ≤ t B := by
    refine le_trans ?_ (hpow B)
    rw [← Real.log_le_log_iff hH (by positivity), Real.log_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg B))
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact Nat.le_ceil _
  have hex : ∃ k, H ≤ t k := ⟨B,hB⟩
  exact ⟨Nat.find hex, fun k hk => lt_of_not_ge (Nat.find_min hex hk),
    Nat.find_spec hex, Nat.find_min' hex hB⟩

/-- A uniform explicit small-accuracy bound. The parameter A can be
any upper bound at most 3R. -/
theorem growth_budget_le {δ H A R ε : ℝ} (hAR : A ≤ 3 * R)
    (he : 0 < ε) (he' : ε ≤ R / 2) (hd : 0 < δ) (hH : 0 < H)
    (hscale : 1 + δ⁻¹ ≤ 16 * Real.sqrt A) (hh : H ≤ 2 * A / ε) :
    ⌈(1 + δ⁻¹) * Real.log H⌉₊ ≤ ⌈64 * Real.sqrt A * Real.log (R / ε)⌉₊ := by
  have hr : 2 ≤ R / ε := (le_div_iff₀ he).mpr (by linarith)
  have hl := Real.log_nonneg (show 1 ≤ R / ε by linarith)
  have hl' : Real.log H ≤ 4 * Real.log (R / ε) := by
    have hcube : 6 ≤ (R / ε) ^ 3 :=
      (show (6 : ℝ) ≤ 2 ^ 3 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) hr _)
    calc
      Real.log H ≤ Real.log ((R / ε) ^ 4) := by
        apply Real.log_le_log hH
        apply hh.trans
        rw [pow_succ]
        exact (show 2 * A / ε ≤ 6 * (R / ε) by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by linarith) he.le).trans
          (mul_le_mul_of_nonneg_right hcube (by linarith))
      _ = _ := by rw [Real.log_pow]; norm_num
  apply Nat.ceil_mono
  calc
    _ ≤ (1 + δ⁻¹) * (4 * Real.log (R / ε)) :=
      mul_le_mul_of_nonneg_left hl' (by positivity)
    _ ≤ 16 * Real.sqrt A * (4 * Real.log (R / ε)) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = _ := by ring

end InteriorPoint
