/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.TrustRegion.RadiusPotential
public import Mathlib.Topology.Order.MonotoneConvergence

/-! # Trust-region residuals: small subsequences and convergence -/

public section

open Filter Topology

namespace TrustRegion

variable {e M R P : ℕ → ℝ}

/-- A divergent reciprocal envelope excludes a positive lower bound on the residual
when every large-residual step eventually satisfies the two radius alternatives. -/
theorem no_positive_tail {b a p : ℝ}
    (hb : 0 < b) (hb' : b < 1) (ha : b ≤ a)
    (hM : ∀ k, 0 < M k) (hN : Monotone M) (hr : ∀ k, 0 < R k)
    (hp : ∀ k, p ≤ P k) (hs : ¬Summable (fun k => 1 / M k))
    (hu : ∀ δ : ℝ, 0 < δ → ∃ t c : ℝ, 0 < t ∧ 0 < c ∧
      ∀ᶠ k in atTop, δ ≤ e k →
        (t / M k ≤ R (k + 1) ∧ R (k + 1) ≤ b * R k ∧ P (k + 1) ≤ P k) ∨
        (R k ≤ R (k + 1) ∧ R (k + 1) ≤ a * R k ∧
          c * min (R k) (1 / M k) ≤ P k - P (k + 1))) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, δ ≤ e k := by
  rintro ⟨δ, hδ, he⟩
  obtain ⟨t, c, ht, hc, h⟩ := hu δ hδ
  obtain ⟨N, hn⟩ := eventually_atTop.1 (h.and he)
  let τ := min t (R N * M N)
  have hτ : 0 < τ := lt_min ht (mul_pos (hr _) (hM _))
  have hlow (k : ℕ) : τ / M (k + N) ≤ R (k + N) := by
    induction k with
    | zero => rw [zero_add, div_le_iff₀ (hM _)]; exact min_le_right _ _
    | succ k ih =>
      rw [Nat.succ_add]
      refine (div_le_div_of_nonneg_left hτ.le (hM _) (hN (Nat.le_succ _))).trans ?_
      obtain ⟨hu', he'⟩ := hn (k + N) (Nat.le_add_left _ _)
      rcases hu' he' with hbad | hgood
      · exact (div_le_div_of_nonneg_right (min_le_left _ _) (hM _).le).trans hbad.1
      · exact ih.trans hgood.1
  apply hs
  rw [← summable_nat_add_iff N]
  refine summable_of_radius_alternative (Δ := fun k => R (k + N))
    (P := fun k => P (k + N)) (M := fun k => M (k + N)) hb hb' ha hτ
    (mul_pos hc (lt_min hτ zero_lt_one)) (fun _ => hM _)
    (fun i j hij => hN (Nat.add_le_add_right hij _)) hlow (fun _ => hp _) ?_
  intro k
  simp only [Nat.add_right_comm k 1 N]
  obtain ⟨hu', he'⟩ := hn (k + N) (Nat.le_add_left _ _)
  rcases hu' he' with hbad | hgood
  · exact Or.inl hbad.2
  refine Or.inr ⟨hgood.2.1, le_trans ?_ hgood.2.2⟩
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact le_min ((div_le_div_of_nonneg_right (min_le_left _ _) (hM _).le).trans (hlow k))
    (div_le_div_of_nonneg_right (min_le_right _ _) (hM _).le)

/-- A small subsequence forces convergence if the decrease of the residual
above each positive threshold is controlled by a convergent merit function.
The estimate allows the residual to increase on individual steps. -/
theorem tendsto_zero_of_merit {p : ℝ} (he : ∀ k, 0 ≤ e k)
    (hs : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, δ ≤ e k)
    (hp : Tendsto P atTop (𝓝 p))
    (hu : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      δ ≤ e k → e k ≤ e (k + 1) + C * (P k - P (k + 1))) :
    Tendsto e atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro η hη
  obtain ⟨C, hc, hu'⟩ := hu (η / 2) (half_pos hη)
  obtain ⟨N, hn⟩ := eventually_atTop.1 hu'
  obtain ⟨L, hl⟩ := Metric.cauchySeq_iff.mp (hp.const_mul C).cauchySeq (η / 2) (half_pos hη)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop L] with k hk hk'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he _)]
  by_contra! h
  have hi (j) (hj : k ≤ j) : e k ≤ e j + C * (P k - P j) := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have hbound := hl k hk' j (hk'.trans hj)
      rw [Real.dist_eq] at hbound
      have hh : C * (P k - P j) < η / 2 := by
        rw [mul_sub]
        exact (abs_lt.mp hbound).2
      have hδ : η / 2 ≤ e j := by linarith
      linarith [hn j (hk.trans hj) hδ]
  refine hs ⟨η / 2, half_pos hη, eventually_atTop.2 ⟨k, ?_⟩⟩
  intro j hj
  have hbound := hl k hk' j (hk'.trans hj)
  rw [Real.dist_eq] at hbound
  have hh := (abs_lt.mp hbound).2
  linarith [hi j hj]

/-- With bounded curvature and positive acceptance threshold, a large residual
can decrease only by a multiple of the merit drop once the latter is small. -/
theorem descent_control {c L B : ℝ} {a : ℕ → ℝ}
    (hc : 0 < c) (hl : 0 ≤ L) (hb : 0 < B)
    (hM : ∀ k, 0 < M k ∧ M k ≤ B) (hd : Tendsto (fun k => P k - P (k + 1)) atTop (𝓝 0))
    {δ : ℝ} (hu : ∀ᶠ k in atTop, δ ≤ e k →
      (e k ≤ e (k + 1) ∧ P (k + 1) ≤ P k) ∨
      (e k ≤ e (k + 1) + L * a k ∧ c * min (a k) (1 / M k) ≤ P k - P (k + 1))) :
    ∀ᶠ k in atTop, δ ≤ e k → e k ≤ e (k + 1) + L / c * (P k - P (k + 1)) := by
  filter_upwards [hu, hd.eventually (gt_mem_nhds (show 0 < c * (1 / B) by positivity))]
    with k hk hsmall
  intro hδ
  rcases hk hδ with h | h
  · exact h.1.trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (sub_nonneg.mpr h.2)))
  have hlt : a k < 1 / M k := by
    by_contra! hle
    have h' := h.2
    rw [min_eq_right hle] at h'
    exact (not_le_of_gt hsmall) ((mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (hM k).1 (hM k).2) hc.le).trans h')
  have h' := h.2
  rw [min_eq_left hlt.le] at h'
  refine h.1.trans (add_le_add le_rfl ?_)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).mpr (by rwa [mul_comm])) hl

end TrustRegion
