module

public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.MetricSpace.Bounded

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

open scoped BigOperators
open Bornology

@[expose] public section

/-- The sequence of partial sums of reciprocal squares of positive natural numbers has bounded range. -/
theorem one_div_nat_sq_partialSums_isBounded :
    IsBounded
      (Set.range (fun m : ℕ ↦ ∑ n ∈ Finset.range m, 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := by
  have hsummable : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hshifted : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ)) :=
    (summable_nat_add_iff 1).2 hsummable
  simpa using hshifted.hasSum.tendsto_sum_nat.cauchySeq.isBounded_range

/-- The harmonic sums over the first `n + 1` reciprocal successors are monotone and have no upper bound. -/
theorem Real.harmonic_partial_sums_unbounded :
    Monotone
        (fun n : ℕ =>
          Finset.sum (Finset.range (n + 1)) (fun k : ℕ => (1 : ℝ) / (k + 1))) ∧
      ¬ BddAbove (Set.range
        (fun n : ℕ =>
          Finset.sum (Finset.range (n + 1)) (fun k : ℕ => (1 : ℝ) / (k + 1)))) := by
  classical
  set s : ℕ → ℝ :=
    fun n => Finset.sum (Finset.range (n + 1)) (fun k : ℕ => (1 : ℝ) / (k + 1))
  have hs_mono : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    have hsucc :
        s (n + 1) = s n + (1 : ℝ) / (n + 2) := by
      have h :=
        (Finset.sum_range_succ (n := n + 1)
          (f := fun k : ℕ => (1 : ℝ) / (k + 1)))
      -- rewrite the sums in terms of `s`
      have hrewrite : ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 := by ring
      simpa [s, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        one_div, hrewrite] using h
    have hpos : 0 ≤ (1 : ℝ) / (n + 2) := by
      have hpos' : 0 < (n + 2 : ℝ) := by exact_mod_cast Nat.succ_pos (n + 1)
      exact div_nonneg (by norm_num) hpos'.le
    have hle : s n ≤ s n + (1 : ℝ) / (n + 2) := by linarith
    simpa [hsucc] using hle
  refine ⟨?_, ?_⟩
  · simpa [s] using hs_mono
  · intro hB
    rcases hB with ⟨B, hB⟩
    -- consider the unshifted partial sums
    let t : ℕ → ℝ :=
      fun n => Finset.sum (Finset.range n) (fun k : ℕ => (1 : ℝ) / (k + 1))
    have ht : Filter.Tendsto t Filter.atTop Filter.atTop :=
      Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hB1 := (Filter.tendsto_atTop.1 ht) (B + 1)
    rcases (Filter.eventually_atTop.1 hB1) with ⟨N, hN⟩
    have hge_t : B + 1 ≤ t N := hN N (le_rfl)
    have hsum_s :
        s N = t N + (1 : ℝ) / (N + 1) := by
      have h :=
        (Finset.sum_range_succ (n := N)
          (f := fun k : ℕ => (1 : ℝ) / (k + 1)))
      simpa [s, t, Nat.succ_eq_add_one, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
    have hpos : 0 ≤ (1 : ℝ) / (N + 1) := by
      have hpos' : 0 < (N + 1 : ℝ) := by exact_mod_cast Nat.succ_pos N
      exact div_nonneg (by norm_num) hpos'.le
    have hge_s : B + 1 ≤ s N := by
      have hle : t N ≤ s N := by linarith [hsum_s]
      exact le_trans hge_t hle
    have hcontr := hB (Set.mem_range_self N)
    linarith

end
