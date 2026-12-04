/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Lean.Elab.Tactic.Omega
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.UrysohnsLemma
public import ReasLib.Analysis.MetricSpace.Sequence
public import ReasLib.MergeRecovery.PrivateAccess

/-!
# Connected cluster sets of sequences

In a proper metric space, the cluster points of a bounded sequence form
a connected set if the distances between successive terms tend to zero.
The range has compact closure. If the cluster set could be separated into
two nonempty closed pieces, uniform continuity of a separating function
on that closure would force all sufficiently late terms to stay on one
side, contradicting the presence of cluster points on both sides.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces* (2017), Chapter 1.
-/

@[expose] public section

section

/- A real sequence converges from a starting index when every positive error bounds all sufficiently late absolute differences. -/
open Filter

/- A sequence is a subsequence from a starting index when a strictly increasing index map stays above that index and produces the sequence. -/
universe u

section

variable {α : Type u} [PseudoMetricSpace α]

/- A sequential cluster point has a strictly increasing subsequence whose distances to
that point converge to zero. -/
end

end

open Set Filter Topology Bornology

/- A bounded sequence with vanishing successive distances has a connected cluster
set in any proper metric space. The statement is independent of optimization,
linear structure, and the particular norm chosen on a product. -/
theorem Bornology.IsBounded.isConnected_setOf_mapClusterPt
    {X : Type*} [MetricSpace X] [ProperSpace X] {u : ℕ → X}
    (hb : IsBounded (range u))
    (hstep : Tendsto (fun n => dist (u (n+1)) (u n)) atTop (𝓝 0)) :
    IsConnected {x | MapClusterPt x atTop u} := by
  let K : Set X := {x | MapClusterPt x atTop u}
  have hclosed : IsClosed K := isClosed_setOfPred_clusterPt
  have hC : IsCompact (closure (range u)) := hb.isCompact_closure
  have hmem : ∀ᶠ n in atTop, u n ∈ closure (range u) :=
    Eventually.of_forall (fun n => subset_closure (mem_range_self n))
  have hKsub : K ⊆ closure (range u) := by
    intro x hx
    exact isClosed_closure.mem_of_mapClusterPt hx hmem
  have hK : IsCompact K := hC.of_isClosed_subset hclosed hKsub
  have hne : K.Nonempty := by
    obtain ⟨x,_,hx⟩ := hC.exists_mapClusterPt_of_frequently hmem.frequently
    exact ⟨x,hx⟩
  have ht : Tendsto u atTop (𝓝ˢ K) :=
    hC.tendsto_nhdsSet_of_mapClusterPt hmem (fun x _ hx => hx)
  refine ⟨hne, ?_⟩
  rw [isPreconnected_closed_iff]
  by_contra hn
  push Not at hn
  obtain ⟨a,b,ha,hb,hcover,hna,hnb,hdisj⟩ := hn
  let A := K ∩ a
  let B := K ∩ b
  have hA : IsClosed A := hclosed.inter ha
  have hB : IsClosed B := hclosed.inter hb
  have hAB : Disjoint A B := by
    rw [Set.disjoint_iff_inter_eq_empty]
    simpa only [A,B,←inter_inter_distrib_left] using hdisj
  obtain ⟨w,hwA,hwB,_⟩ := exists_continuous_zero_one_of_isClosed hA hB hAB
  have hopen : IsOpen {x | w x < (1/4:ℝ) ∨ (3/4:ℝ) < w x} :=
    (isOpen_lt w.continuous continuous_const).union (isOpen_lt continuous_const w.continuous)
  have hUV : ∀ᶠ n in atTop, w (u n) < (1/4:ℝ) ∨ (3/4:ℝ) < w (u n) := by
    apply ht (hopen.mem_nhdsSet.mpr ?_)
    intro x hx
    rcases hcover hx with hxa | hxb
    · left; rw [hwA ⟨hx,hxa⟩]; norm_num
    · right; rw [hwB ⟨hx,hxb⟩]; norm_num
  have huc := hC.uniformContinuousOn_of_continuous w.continuous.continuousOn
  obtain ⟨δ,hδ,hbound⟩ := Metric.uniformContinuousOn_iff.mp huc (1/2) (by norm_num)
  have hsmall : ∀ᶠ n in atTop, |w (u (n+1))-w (u n)| < (1/2:ℝ) := by
    filter_upwards [hstep.eventually (eventually_lt_nhds hδ)] with n hn
    have hh := hbound (u (n+1)) (subset_closure (mem_range_self (n+1)))
      (u n) (subset_closure (mem_range_self n)) hn
    simpa only [Real.dist_eq] using hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hUV.and hsmall)
  have hsides : (∀ n ≥ N, w (u n) < (1/4:ℝ)) ∨ (∀ n ≥ N, (3/4:ℝ) < w (u n)) := by
    rcases (hN N le_rfl).1 with hleft | hright
    · left
      have hi : ∀ k, w (u (N+k)) < (1/4:ℝ) := by
        intro k; induction k with
        | zero => simpa using hleft
        | succ k ih =>
          rcases (hN (N+k+1) (by omega)).1 with hl | hr
          · exact hl
          · have hh := (abs_lt.mp (hN (N+k) (by omega)).2).2
            norm_num only [Nat.succ_eq_add_one] at *
            linarith
      intro n hn; simpa only [Nat.add_sub_of_le hn] using hi (n-N)
    · right
      have hi : ∀ k, (3/4:ℝ) < w (u (N+k)) := by
        intro k; induction k with
        | zero => simpa using hright
        | succ k ih =>
          rcases (hN (N+k+1) (by omega)).1 with hl | hr
          · have hh := (abs_lt.mp (hN (N+k) (by omega)).2).1
            norm_num only [Nat.succ_eq_add_one] at *
            linarith
          · exact hr
      intro n hn; simpa only [Nat.add_sub_of_le hn] using hi (n-N)
  rcases hsides with hl | hr
  · obtain ⟨x,hxK,hxb⟩ := hnb
    obtain ⟨φ,hφ,hconv⟩ := MapClusterPt.tendsto_subseq hxK
    have hlim := (w.continuous.tendsto x).comp hconv
    have hle : w x ≤ (1/4:ℝ) := le_of_tendsto hlim (by
      filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop N] with n hn
      exact (hl _ hn).le)
    rw [hwB ⟨hxK,hxb⟩] at hle
    norm_num at hle
  · obtain ⟨x,hxK,hxa⟩ := hna
    obtain ⟨φ,hφ,hconv⟩ := MapClusterPt.tendsto_subseq hxK
    have hlim := (w.continuous.tendsto x).comp hconv
    have hle : (3/4:ℝ) ≤ w x := ge_of_tendsto hlim (by
      filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop N] with n hn
      exact (hr _ hn).le)
    rw [hwA ⟨hxK,hxa⟩] at hle
    norm_num at hle
