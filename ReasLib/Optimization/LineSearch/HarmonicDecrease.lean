/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A harmonic decrease criterion

In conjugate-gradient methods, an upper bound for the increments of
the squared normalized directions yields a harmonic lower bound on
the objective decrease unless the gradient is arbitrarily small.
-/

public section

namespace LineSearch

open Filter Topology

/-- If a positive lower bound for the residuals would imply bounded
increments of an inverse decrease estimate, zero is a cluster point. -/
theorem clusterPt_zero_of_harmonic_decrease {g r F : ℕ → ℝ}
    (hg : ∀ k, 0 ≤ g k) (hF : BddBelow (Set.range F))
    (hdrop : ∀ k, 0 ≤ F k - F (k + 1) ∧ 1 ≤ r k * (F k - F (k + 1)))
    (hinc : ∀ ε > 0, ∃ C : ℝ, ∀ k, ε ≤ g (k + 1) → r (k + 1) ≤ r k + C) :
    MapClusterPt 0 atTop g := by
  refine mapClusterPt_iff_frequently.mpr fun s hs => ?_
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hs
  by_contra hn
  obtain ⟨N,hN⟩ := eventually_atTop.1 (not_frequently.mp hn)
  obtain ⟨C,hC⟩ := hinc ε hε
  obtain ⟨b,hb⟩ := hF
  let B := max (r N) C
  have hr (k : ℕ) : r (N + k) ≤ (k + 1 : ℝ) * B := by
    induction k with
    | zero => simp [B]
    | succ k ih =>
      have hε' : ε ≤ g (N + k + 1) := by
        by_contra! hlt
        apply hN (N + k + 1) (by omega)
        apply hsub
        rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hg _)]
      rw [← Nat.add_assoc, Nat.cast_succ]
      exact (hC _ hε').trans (by
        rw [add_mul, one_mul]
        exact add_le_add ih (le_max_right _ _))
  have hbound (k : ℕ) :
      1 / (↑(k + 1) : ℝ) ≤ B * (F (N+k) - F (N+k+1)) := by
    rw [Nat.cast_succ, div_le_iff₀ (by positivity : (0 : ℝ) < k + 1), mul_comm _ ((k:ℝ)+1),
      ← mul_assoc]
    exact (hdrop _).2.trans (mul_le_mul_of_nonneg_right (hr k) (hdrop _).1)
  have hB : 0 ≤ B := by
    have h := hbound 0
    norm_num at h
    by_contra! hneg
    linarith [mul_nonpos_of_nonpos_of_nonneg hneg.le (hdrop N).1]
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine summable_of_sum_range_le (fun i => by positivity) (c := B * (F N - b)) fun n => ?_
  calc
    _ ≤ ∑ i ∈ Finset.range n, B * (F (N+i) - F (N+i+1)) :=
      Finset.sum_le_sum (fun i _ => hbound i)
    _ = B * (F N - F (N+n)) := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_range_sub' (fun i => F (N + i)) n
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left (hb ⟨_,rfl⟩) _) hB

end LineSearch
