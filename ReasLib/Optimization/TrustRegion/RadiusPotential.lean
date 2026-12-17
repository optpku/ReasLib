/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Summability from a changing trust radius

A logarithmic term tracks radius contractions. Monotone increases in the curvature
bound are accounted for without counting the unsuccessful trials in each block.
-/

public section

noncomputable section

open Real

namespace TrustRegion

/-- Weighted logarithm of the scaled radius with the offset for contraction b. -/
def radiusCost (b τ Δ M : ℝ) : ℝ :=
  (1 - log b + log (Δ * M / τ)) / M

theorem radiusCost_nonneg {b τ Δ M : ℝ} (hb : 0 < b) (hb' : b < 1) (ht : 0 < τ)
    (hM : 0 < M) (hd : τ / M ≤ Δ) : 0 ≤ radiusCost b τ Δ M := by
  have hz := log_nonneg (show 1 ≤ Δ * M / τ from (one_le_div ht).mpr
    ((div_le_iff₀ hM).mp hd))
  exact div_nonneg (by linarith [log_neg hb hb']) hM.le

theorem radiusCost_next {b a τ Δ Δ' M N : ℝ}
    (hb : 0 < b) (ha : b ≤ a) (ht : 0 < τ)
    (hM : 0 < M) (hN : M ≤ N) (hd : τ / M ≤ Δ)
    (hd' : 0 < Δ') (hu : Δ' ≤ a * Δ) :
    radiusCost b τ Δ' N ≤ radiusCost b τ Δ M + log a / M := by
  have hap := hb.trans_le ha
  have hnp := hM.trans_le hN
  have hdp : 0 < Δ := (div_pos ht hM).trans_le hd
  have hr : 1 ≤ N / M := (one_le_div hM).mpr hN
  have hx : 1 ≤ Δ * M / τ := (one_le_div ht).mpr ((div_le_iff₀ hM).mp hd)
  let U := 1 - log b + log (Δ * M / τ) + log a
  have hU : 1 ≤ U := by
    unfold U
    linarith [log_nonneg hx, log_le_log hb ha]
  have hl : log (Δ' * N / τ) ≤ log a + log (Δ * M / τ) + log (N / M) := by
    rw [← log_mul hap.ne' (by positivity), ← log_mul (by positivity) (by positivity)]
    refine log_le_log (by positivity) ?_
    calc
      _ ≤ a * Δ * N / τ := by gcongr
      _ = _ := by field_simp
  unfold radiusCost
  rw [← add_div, div_le_iff₀ hnp]
  calc
    _ ≤ U + (N / M - 1) := by
      unfold U
      linarith [log_le_sub_one_of_pos (div_pos hnp hM)]
    _ ≤ U * (N / M) := by nlinarith
    _ = U / M * N := by ring

/-- Summability when each step either contracts the radius with nonincreasing merit,
or gives a merit decrease proportional to the reciprocal curvature bound. -/
theorem summable_of_radius_alternative {b a τ c p₀ : ℝ} {Δ M P : ℕ → ℝ}
    (hb : 0 < b) (hb' : b < 1) (ha : b ≤ a) (ht : 0 < τ) (hc : 0 < c)
    (hM : ∀ k, 0 < M k) (hN : Monotone M) (hd : ∀ k, τ / M k ≤ Δ k)
    (hp : ∀ k, p₀ ≤ P k)
    (hu : ∀ k, (Δ (k + 1) ≤ b * Δ k ∧ P (k + 1) ≤ P k) ∨
      (Δ (k + 1) ≤ a * Δ k ∧ c / M k ≤ P k - P (k + 1))) :
    Summable (fun k => 1 / M k) := by
  let L := (log a - log b) / c
  have hL : 0 ≤ L := div_nonneg (sub_nonneg.mpr (log_le_log hb ha)) hc.le
  let V (k : ℕ) := radiusCost b τ (Δ k) (M k) + L * (P k - p₀)
  have hv (k : ℕ) : 0 ≤ V k := add_nonneg (radiusCost_nonneg hb hb' ht (hM k) (hd k))
    (mul_nonneg hL (sub_nonneg.mpr (hp k)))
  have hneg : 0 < -log b := neg_pos.mpr (log_neg hb hb')
  have hstep (k : ℕ) : -log b / M k ≤ V k - V (k + 1) := by
    have hpos := (div_pos ht (hM (k + 1))).trans_le (hd (k + 1))
    unfold V
    rw [neg_div]
    rcases hu k with h | h
    · have H := radiusCost_next hb le_rfl ht (hM k) (hN (Nat.le_succ k)) (hd k) hpos h.1
      linarith [mul_le_mul_of_nonneg_left h.2 hL]
    · have H := radiusCost_next hb ha ht (hM k) (hN (Nat.le_succ k)) (hd k) hpos h.1
      have hl := mul_le_mul_of_nonneg_left h.2 hL
      have he : L * (c / M k) = log a / M k - log b / M k := by
        rw [← sub_div, ← mul_div_assoc, show L * c = log a - log b from div_mul_cancel₀ _ hc.ne']
      rw [he] at hl
      linarith
  have hsum : Summable (fun k => -log b / M k) := by
    apply summable_of_sum_range_le (c := V 0) (fun k => (div_pos hneg (hM k)).le)
    intro n
    refine (Finset.sum_le_sum (s := Finset.range n) (fun k _ => hstep k)).trans ?_
    rw [Finset.sum_range_sub']
    exact sub_le_self _ (hv n)
  refine (hsum.div_const (-log b)).congr ?_
  intro k
  have hk := hM k
  have hne := (log_neg hb hb').ne
  field_simp

end TrustRegion
end
