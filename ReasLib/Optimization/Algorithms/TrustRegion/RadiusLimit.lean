/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: W. Sun and Y.-X. Yuan, Optimization Theory and Methods:
Nonlinear Programming, Lemma 13.6.7.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Radius and residual limits for trust-region methods

The decrease of the merit function pays for the radius on successful steps.
Other steps contract the radius. If a residual stays large, a local model
estimate forces steps to be successful. Bound the loss of residual along
such a stretch by the loss of merit to exclude repeated excursions.
-/

public section

namespace TrustRegion

open Filter Topology

/-- Convergence of a lower bounded merit function that is eventually nonincreasing. -/
theorem merit_converges {f : ℕ → ℝ} {B : ℝ} (hb : ∀ᶠ k in atTop, B ≤ f k)
    (hm : ∀ᶠ k in atTop, f (k + 1) ≤ f k) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.and hm)
  have hanti : Antitone (fun k => f (k + N)) :=
    antitone_nat_of_succ_le fun k => by
      simpa [Nat.succ_add] using (hN (k + N) (Nat.le_add_left ..)).2
  have hbounded : BddBelow (Set.range fun k => f (k + N)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hN (k + N) (Nat.le_add_left ..)).1
  exact ⟨_, (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciInf hanti hbounded)⟩

/-- A radius sequence with occasional restarts tends to zero if restarts
are eventually small and the other updates contract uniformly. -/
theorem radius_tendsto_zero {Δ : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hΔ : ∀ᶠ k in atTop, 0 ≤ Δ k)
    (hstep : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      Δ (k + 1) < ε ∨ Δ (k + 1) ≤ q * Δ k) :
    Tendsto Δ atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => hΔ.mono fun _ hk => ha.trans_le hk, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hstep ε hε)
  have hex : ∃ i : ℕ, N ≤ i ∧ Δ i < ε := by
    by_contra! h
    have hgeom (j : ℕ) : Δ (N + j) ≤ q ^ j * Δ N := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.add_succ, pow_succ', mul_assoc]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hq)
        exact (hN _ (Nat.le_add_right N j)).resolve_left
          (not_lt_of_ge (h _ (Nat.le_add_right N (j+1))))
    have ht : Tendsto (fun j : ℕ => q ^ j * Δ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const (Δ N)
    obtain ⟨j, hj⟩ := (ht.eventually_lt_const hε).exists
    exact hj.not_ge ((h _ (Nat.le_add_right N j)).trans (hgeom j))
  obtain ⟨i, hi, hsmall⟩ := hex
  refine eventually_atTop.mpr ⟨i, ?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hsmall
  | succ j hj ih =>
    rcases hN j (hi.trans hj) with hj'|hj'
    · exact hj'
    · exact hj'.trans_lt ((mul_le_mul_of_nonneg_left ih.le hq).trans_lt
        (mul_lt_of_lt_one_left hε hq'))

/-- The next radius on a successful step is bounded by a multiple of
the decrease. On every other step it contracts. -/
theorem radius_tendsto_zero_of_merit {Δ f : ℕ → ℝ} {L q C : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1)
    (ht : Tendsto f atTop (𝓝 L)) (hΔ : ∀ᶠ k in atTop, 0 ≤ Δ k)
    (hstep : ∀ᶠ k in atTop, Δ (k + 1) ≤ C * (f k - f (k + 1)) ∨
      Δ (k + 1) ≤ q * Δ k) :
    Tendsto Δ atTop (𝓝 0) := by
  have hdif : Tendsto (fun k => C * (f k - f (k + 1))) atTop (𝓝 0) := by
    simpa using (ht.sub ((tendsto_add_atTop_iff_nat 1).mpr ht)).const_mul C
  refine radius_tendsto_zero hq hq' hΔ ?_
  intro ε hε
  filter_upwards [hdif.eventually_lt_const hε, hstep] with k hk h
  exact h.imp_left (fun hle => hle.trans_lt hk)

theorem not_eventually_nondecreasing {Δ : ℕ → ℝ}
    (hpos : ∀ᶠ k in atTop, 0 < Δ k) (ht : Tendsto Δ atTop (𝓝 0))
    (hm : ∀ᶠ k in atTop, Δ k ≤ Δ (k + 1)) : False := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpos.and hm)
  have hle (j : ℕ) (hj : N ≤ j) : Δ N ≤ Δ j := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ih.trans (hN j hj).2
  obtain ⟨j, hj, hsmall⟩ := ((eventually_ge_atTop N).and
    (ht.eventually_lt_const (hN N le_rfl).1)).exists
  exact hsmall.not_ge (hle j hj)

/-- A residual which can change only by a bounded multiple of the merit
decrease on successful stretches must tend to zero. The success condition
is needed only on stages with residual bounded away from zero. -/
theorem residual_tendsto_zero {Δ c f : ℕ → ℝ} {L C : ℝ}
    (hpos : ∀ᶠ k in atTop, 0 < Δ k) (ht : Tendsto Δ atTop (𝓝 0))
    (hf : Tendsto f atTop (𝓝 L)) (hc : ∀ᶠ k in atTop, 0 ≤ c k)
    (hstep : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ε ≤ c k →
      Δ k ≤ Δ (k + 1) ∧ c k - c (k + 1) ≤ C * (f k - f (k + 1))) :
    Tendsto c atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => hc.mono fun _ hk => ha.trans_le hk, ?_⟩
  intro ε hε
  have hlim := hf.const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hstep _ (half_pos hε)).and
    ((hlim.eventually_lt_const (show C * L < C * L + ε / 4 by linarith)).and
      (hlim.eventually_const_lt (show C * L - ε / 4 < C * L by linarith))))
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro k hk
  by_contra! hlarge
  have hpersist (i : ℕ) (hi : k ≤ i) : ε / 2 ≤ c i ∧
      c k - c i ≤ C * (f k - f i) := by
    induction i, hi using Nat.le_induction with
    | base => exact ⟨by linarith, by simp⟩
    | succ i hi ih =>
      have h1 := ((hN i (hk.trans hi)).1 ih.1).2
      have h2 : c k - c (i+1) ≤ C * (f k - f (i+1)) := by
        linarith only [ih.2, h1]
      exact ⟨by linarith only [hlarge, h2, (hN k hk).2.1,
        (hN (i+1) (hk.trans (hi.trans (Nat.le_succ _)))).2.2], h2⟩
  apply not_eventually_nondecreasing hpos ht
  exact eventually_atTop.mpr ⟨k, fun i hi =>
    ((hN i (hk.trans hi)).1 (hpersist i hi).1).1⟩

end TrustRegion
