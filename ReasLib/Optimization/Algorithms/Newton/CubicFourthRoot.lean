/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.Newton.CubicComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The fourth-root phase of the cubic comparison

The strong-convexity growth bound gives a changing radius `√q`. Four
linear pieces account for the slower decrease of the fourth root near 1.
-/

public section

namespace CubicComparison

variable {q u r t : ℝ}

/-- An interpolation parameter for small gaps. -/
private theorem small_polynomial (ht : 1 ≤ t) :
    2 * (t ^ 4 - (t - 1 / 4) ^ 4) ^ 2 ≤ 3 * t ^ 2 * (t - 1 / 4) ^ 4 := by
  let x := t - 1
  have hx : 0 ≤ x := sub_nonneg.mpr ht
  rw [← sub_nonneg, show t = x + 1 by unfold x; ring]
  ring_nf
  positivity

theorem Comparison.quarter (h : Comparison (t ^ 4) u r)
    (ht : 1 ≤ t) (hub : u ≤ t ^ 2) :
    r ≤ (t - 1 / 4) ^ 4 := by
  have ht' : 0 < t := by linarith
  let a := (t ^ 4 - (t - 1 / 4) ^ 4) / t ^ 4
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr
    (pow_le_pow_left₀ (by linarith) (by linarith) 4)) (by positivity)
  have ha' : a ≤ 1 := (div_le_one (by positivity)).mpr (by
    linarith [pow_nonneg (show 0 ≤ t - 1 / 4 by linarith) 4])
  have hb : 2 * a ^ 2 * t ^ 2 ≤ 3 * (1 - a) := by
    unfold a
    field_simp
    linarith only [small_polynomial ht]
  have hb' : 2 * a ^ 2 * u ≤ 3 * (1 - a) :=
    (mul_le_mul_of_nonneg_left hub (by positivity)).trans hb
  have he : (1 - a) * t ^ 4 = (t - 1 / 4) ^ 4 := by
    unfold a
    field_simp
    ring
  linarith only [h a ⟨ha, ha'⟩, he,
    mul_le_mul_of_nonneg_left hb' (show 0 ≤ a * u ^ 2 by positivity)]

private theorem intermediate_polynomial (ht : 23 / 10 ≤ t) :
    t ^ 4 - 4 / 3 * t ^ 3 + t ^ 2 ≤ (t - 4 / 15) ^ 4 := by
  let x := t - 23 / 10
  have hx : 0 ≤ x := sub_nonneg.mpr ht
  rw [← sub_nonneg, show t = x + 23 / 10 by unfold x; ring]
  ring_nf
  positivity

private theorem medium_polynomial (ht : 3 ≤ t) :
    t ^ 4 - 4 / 3 * t ^ 3 + t ^ 2 ≤ (t - 2 / 7) ^ 4 := by
  let x := t - 3
  have hx : 0 ≤ x := sub_nonneg.mpr ht
  rw [← sub_nonneg, show t = x + 3 by unfold x; ring]
  ring_nf
  positivity

private theorem large_polynomial (ht : 9 / 2 ≤ t) :
    t ^ 4 - 4 / 3 * t ^ 3 + t ^ 2 ≤ (t - 4 / 13) ^ 4 := by
  let x := t - 9 / 2
  have hx : 0 ≤ x := sub_nonneg.mpr ht
  rw [← sub_nonneg, show t = x + 9 / 2 by unfold x; ring]
  ring_nf
  positivity

/-- The common estimate above the first breakpoint. -/
theorem Comparison.fourth (h : Comparison (t ^ 4) u r)
    (ht : 1 ≤ t) (hu : 0 ≤ u) (hub : u ≤ t ^ 2) :
    r ≤ t ^ 4 - 4 / 3 * t ^ 3 + t ^ 2 := by
  have hp : 0 < t := by linarith
  have hb : 1 / t ≤ 1 := (div_le_one hp).mpr ht
  refine (h.damped hu hp hub (by positivity) hb le_rfl ?_).trans ?_
  · field_simp
    ring
  · apply le_of_eq
    field_simp
    ring

/-- The potential has slopes 4, 15/4, 7/2 and 13/4 on successive intervals. -/
noncomputable def potential (t : ℝ) : ℝ :=
  min (13 / 4 * t) (min (7 / 2 * t - 9 / 8) (min (15 / 4 * t - 15 / 8) (4 * t - 49 / 20)))

private theorem potential_lower_aux (ht : 173 / 200 ≤ t) : 1 ≤ potential t := by
  unfold potential
  exact le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith)))

theorem potential_lower (ht : 1 ≤ t) : 1 ≤ potential t :=
  potential_lower_aux (by linarith)

theorem potential_upper (t : ℝ) : potential t ≤ 13 / 4 * t := min_le_left _ _

private theorem fourth_mono {v a : ℝ} (ha : 0 ≤ a) (h : v ^ 4 ≤ a ^ 4) :
    v ≤ a := by
  by_contra! hv
  exact (pow_lt_pow_left₀ hv ha (by decide : 4 ≠ 0)).not_ge h

theorem potential_step {v : ℝ} (h : Comparison (t ^ 4) u (v ^ 4))
    (ht : 1 ≤ t) (hu : 0 ≤ u) (hub : u ≤ t ^ 2) :
    potential v + 1 ≤ potential t := by
  have h₁ := potential_upper v
  have h₂ : potential v ≤ 7 / 2 * v - 9 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : potential v ≤ 15 / 4 * v - 15 / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ : potential v ≤ 4 * v - 49 / 20 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  by_cases hb : 9 / 2 ≤ t
  · have hd := fourth_mono (by linarith)
      ((h.fourth ht hu hub).trans (large_polynomial hb))
    exact le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith)))
  by_cases hm : 3 ≤ t
  · have hd := fourth_mono (by linarith)
      ((h.fourth ht hu hub).trans (medium_polynomial hm))
    exact le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith)))
  by_cases hi : 23 / 10 ≤ t
  · have hd := fourth_mono (by linarith)
      ((h.fourth ht hu hub).trans (intermediate_polynomial hi))
    exact le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith)))
  have hd := fourth_mono (by linarith) (h.quarter ht hub)
  exact le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith)))

/-- The number of steps from a bounded gap until the scaled distance is
strictly below three quarters. The last step across the boundary is included. -/
theorem low_phase_three_quarters {Q U : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hn : ∀ k, 0 ≤ U k)
    (hg : ∀ k, U k ^ 2 ≤ Q k)
    (h : ∀ k, Comparison (Q k) (U k) (Q (k+1))) (h₀ : Q 0 ≤ s ^ 4) :
    ∃ n : ℕ, (n : ℝ) ≤ 13 / 4 * s ∧ U n < 3 / 4 := by
  let t := fun k => Real.sqrt (Real.sqrt (Q k))
  have he (k : ℕ) : t k ^ 4 = Q k := by
    have hp := (sq_nonneg _).trans (hg k)
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    unfold t
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hp]
  have hu (k : ℕ) : U k ≤ t k ^ 2 := by
    have hh := hg k
    rw [← he k, show (4 : ℕ) = 2 * 2 by decide, pow_mul] at hh
    exact le_of_sq_le_sq hh (sq_nonneg _)
  by_contra hnone
  have aux (k : ℕ) (hb : (k : ℝ) ≤ 13 / 4 * s)
      (hp : (k : ℝ) + potential (t k) ≤ 13 / 4 * s) : 1 ≤ t k := by
    have hmin : 3 / 4 ≤ U k := le_of_not_gt fun hu => hnone ⟨k, hb, hu⟩
    have ht : 173 / 200 ≤ t k := by
      have hn' : 0 ≤ t k := Real.sqrt_nonneg _
      nlinarith [hu k]
    by_contra! hk
    -- One half step puts Q below 1/2, hence U below 3/4.
    have hs' := h k (1/2) ⟨by norm_num, by norm_num⟩
    have hq : Q k < 1 := by
      rw [← he]
      exact pow_lt_one₀ (Real.sqrt_nonneg _) hk (by decide)
    have hu' : U k ≤ 1 := (hu k).trans (pow_le_one₀ (Real.sqrt_nonneg _) hk.le)
    have hm := mul_le_mul_of_nonneg_right hu' (sq_nonneg (U k))
    refine hnone ⟨k+1, by push_cast; linarith [potential_lower_aux ht], ?_⟩
    nlinarith only [hs', hq, hm, hg (k+1), sq_nonneg (U k)]
  have budget (k : ℕ) : 1 ≤ t k ∧ (k : ℝ) + potential (t k) ≤ 13 / 4 * s := by
    induction k with
    | zero =>
      have hs' := fourth_mono hs ((he 0).le.trans h₀)
      have hp : ((0 : ℕ) : ℝ) + potential (t 0) ≤ 13 / 4 * s := by
        push_cast
        linarith [potential_upper (t 0)]
      exact ⟨aux 0 (by push_cast; positivity) hp, hp⟩
    | succ k ih =>
      have hstep := h k
      rw [← he k, ← he (k+1)] at hstep
      have hd := potential_step hstep ih.1 (hn k) (hu k)
      have hp : ((k+1 : ℕ) : ℝ) + potential (t (k+1)) ≤ 13 / 4 * s := by
        push_cast
        linarith [ih.2]
      exact ⟨aux (k+1) (by push_cast; linarith [ih.2, potential_lower ih.1]) hp, hp⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (13 / 4 * s)
  linarith [(budget k).2, potential_lower (budget k).1]

/-- The number of steps from a bounded gap until the scaled distance is
strictly below one. The last step across the boundary is included. -/
theorem low_phase {Q U : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hn : ∀ k, 0 ≤ U k)
    (hg : ∀ k, U k ^ 2 ≤ Q k)
    (h : ∀ k, Comparison (Q k) (U k) (Q (k+1))) (h₀ : Q 0 ≤ s ^ 4) :
    ∃ n : ℕ, (n : ℝ) ≤ 13 / 4 * s ∧ U n < 1 := by
  obtain ⟨n, hb, hu⟩ := low_phase_three_quarters hs hn hg h h₀
  exact ⟨n, hb, by linarith⟩

end CubicComparison
