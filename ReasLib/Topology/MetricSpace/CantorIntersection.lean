/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# The Cantor intersection theorem

In a complete metric space, a decreasing sequence of nonempty closed sets has
singleton intersection if its first set is bounded and its diameters tend to zero.
Nesting gives nonempty finite intersections and passes boundedness to each set.
Vanishing diameters force any two points in the total intersection to coincide.

The theorem is stated both for antitone sequences and for sequences in which
each set is contained in its predecessor.
-/

public section

universe u

open Set Filter

namespace Metric

variable {X : Type u} [MetricSpace X]

/-- An antitone sequence of sets inherits boundedness from its initial set. -/
theorem isBounded_of_antitone
    (C : ℕ → Set X) (hanti : Antitone C) (hbdd : Bornology.IsBounded (C 0)) :
    ∀ n, Bornology.IsBounded (C n) := by
  intro n
  exact Bornology.IsBounded.subset hbdd (hanti (Nat.zero_le n))

/-- Every finite intersection in an antitone sequence of nonempty sets is nonempty. -/
theorem nonempty_biInter_of_antitone
    (C : ℕ → Set X) (hnonempty : ∀ n, (C n).Nonempty) (hanti : Antitone C) :
    ∀ N, (⋂ n ≤ N, C n).Nonempty := by
  intro N
  rcases hnonempty N with ⟨x, hx⟩
  refine ⟨x, mem_iInter.2 (fun n ↦ mem_iInter.2 (fun hn ↦ ?_))⟩
  exact hanti hn hx

/-- Two points in every member of a bounded sequence coincide when its diameters tend to zero. -/
theorem eq_of_mem_iInter_of_diam_zero
    (C : ℕ → Set X) (hbounded : ∀ n, Bornology.IsBounded (C n))
    (hdiam : Tendsto (Metric.diam ∘ C) atTop (nhds 0))
    {x y : X} (hx : x ∈ ⋂ n, C n) (hy : y ∈ ⋂ n, C n) :
    x = y := by
  by_contra hxy
  have hxy_pos : 0 < dist x y := dist_pos.mpr hxy
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hdiam (dist x y) hxy_pos
  have hxN : x ∈ C N := mem_iInter.mp hx N
  have hyN : y ∈ C N := mem_iInter.mp hy N
  have hdist_le : dist x y ≤ Metric.diam (C N) :=
    Metric.dist_le_diam_of_mem (hbounded N) hxN hyN
  have hdiam_lt : Metric.diam (C N) < dist x y := by
    have hsmall := hN N le_rfl
    simpa [Function.comp, Real.dist_eq,
      abs_of_nonneg (Metric.diam_nonneg : 0 ≤ Metric.diam (C N))] using hsmall
  exact not_lt_of_ge hdist_le hdiam_lt

variable [CompleteSpace X]

/-- In a complete metric space, a bounded antitone sequence of nonempty closed sets with
diameters tending to zero has singleton total intersection. -/
theorem exists_iInter_eq_singleton_of_antitone
    (C : ℕ → Set X) (hnonempty : ∀ n, (C n).Nonempty) (hclosed : ∀ n, IsClosed (C n))
    (hanti : Antitone C) (hbdd : Bornology.IsBounded (C 0))
    (hdiam : Tendsto (Metric.diam ∘ C) atTop (nhds 0)) :
    ∃ x : X, (⋂ n, C n) = {x} := by
  let hbounded : ∀ n, Bornology.IsBounded (C n) :=
    isBounded_of_antitone C hanti hbdd
  let hfinite : ∀ N, (⋂ n ≤ N, C n).Nonempty :=
    nonempty_biInter_of_antitone C hnonempty hanti
  have hdiam' : Tendsto (fun n ↦ Metric.diam (C n)) atTop (nhds 0) := by
    change Tendsto (fun n ↦ Metric.diam (C n)) atTop (nhds 0) at hdiam
    exact hdiam
  have hnonempty_iInter : (⋂ n, C n).Nonempty :=
    Metric.nonempty_iInter_of_nonempty_biInter hclosed hbounded hfinite <|
      hdiam'
  rcases hnonempty_iInter with ⟨x, hx⟩
  refine ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨hx, ?_⟩⟩
  intro y hy
  exact (eq_of_mem_iInter_of_diam_zero C hbounded hdiam (x := x) (y := y) hx hy).symm

/-- The successor-subset formulation of the Cantor intersection theorem. -/
theorem exists_iInter_eq_singleton_of_succ_subset
    (C : ℕ → Set X) (hnonempty : ∀ n, (C n).Nonempty) (hclosed : ∀ n, IsClosed (C n))
    (hnest : ∀ n, C (n + 1) ⊆ C n) (hbdd : Bornology.IsBounded (C 0))
    (hdiam : Tendsto (fun n ↦ Metric.diam (C n)) atTop (nhds 0)) :
    ∃ x : X, (⋂ n, C n) = {x} := by
  simpa [Function.comp] using
    exists_iInter_eq_singleton_of_antitone
      C hnonempty hclosed (antitone_nat_of_succ_le hnest) hbdd hdiam

end Metric

end
