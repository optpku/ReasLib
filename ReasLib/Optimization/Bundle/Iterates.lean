/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Data.Real.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Push
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Linarith

/-! # Finite travel and retention of bundle indices -/

public section

open Filter Topology

namespace BundleDirections

/-- When the merit function pays for the length of each step, the iterates
are Cauchy and the merit converges. Indices start at one. -/
theorem cauchy_of_descent {E : Type*} [PseudoMetricSpace E] {x : ℕ → E}
    {v : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hb : BddBelow (Set.range (fun k => v (k + 1))))
    (hd : ∀ k, 1 ≤ k → a * dist (x (k + 1)) (x k) ≤ v k - v (k + 1)) :
    CauchySeq x ∧ ∃ p, Tendsto v atTop (𝓝 p) := by
  have hm : Antitone (fun k : ℕ => v (k + 1)) := antitone_nat_of_succ_le fun k =>
    sub_nonneg.mp ((mul_nonneg ha.le dist_nonneg).trans (hd _ (Nat.succ_pos k)))
  have ht : Tendsto v atTop (𝓝 (⨅ k : ℕ, v (k + 1))) :=
    (tendsto_add_atTop_iff_nat 1).1 (tendsto_atTop_ciInf hm hb)
  refine ⟨Metric.cauchySeq_iff'.2 ?_, _, ht⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (a * ε) (mul_pos ha hε)
  refine ⟨N + 1, ?_⟩
  intro k hk
  have he : a * dist (x k) (x (N + 1)) ≤ v (N + 1) - v k := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      calc
        _ ≤ a * (dist (x (j + 1)) (x j) + dist (x j) (x (N + 1))) :=
          mul_le_mul_of_nonneg_left (dist_triangle _ _ _) ha.le
        _ ≤ _ := by rw [mul_add]; linarith [hd j (by omega)]
  have hdist := hN (N + 1) (by omega) k (by omega)
  rw [Real.dist_eq] at hdist
  exact (mul_lt_mul_iff_right₀ ha).mp (he.trans_lt ((le_abs_self _).trans_lt hdist))

/-- A memory rule keeping indices at distance at most ε eventually keeps
every existing index. All sufficiently recent points stay close, and each
earlier index can disappear at most once. -/
theorem eventually_retained {E : Type*} [PseudoMetricSpace E] {x : ℕ → E}
    {ε : ℝ} (hε : 0 < ε) (hx : CauchySeq x) {I : ℕ → Finset ℕ}
    (hu : ∀ k, 1 ≤ k → ∀ i, i ∈ I (k + 1) ↔
      (i = k + 1 ∨ i ∈ I k) ∧ dist (x i) (x (k + 1)) ≤ ε) :
    ∀ᶠ k in atTop, I k ⊆ I (k + 1) := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx ε hε
  have hold : ∀ᶠ k in atTop, ∀ i ∈ Set.Iic N, i ∈ I k → i ∈ I (k + 1) := by
    refine (eventually_all_finite (Set.finite_Iic N)).2 ?_
    intro i hi
    change i ≤ N at hi
    by_cases h : ∀ j ≥ N + 1, i ∈ I j
    · filter_upwards [eventually_ge_atTop N] with k hk _
      exact h _ (by omega)
    push Not at h
    obtain ⟨j, hj, hn⟩ := h
    have hgone (k : ℕ) (hk : j ≤ k) : i ∉ I k := by
      induction k, hk using Nat.le_induction with
      | base => exact hn
      | succ k hk ih =>
        intro hmem
        exact ih (((hu k (by omega) i).mp hmem).1.resolve_left (by omega))
    filter_upwards [eventually_ge_atTop j] with k hk hmem
    exact False.elim (hgone k hk hmem)
  filter_upwards [hold, eventually_ge_atTop (N + 1)] with k hk hkn
  intro i hi
  by_cases h : i ≤ N
  · exact hk i h hi
  · exact (hu k (by omega) i).mpr ⟨Or.inr hi, (hN i (by omega) _ (by omega)).le⟩

end BundleDirections
