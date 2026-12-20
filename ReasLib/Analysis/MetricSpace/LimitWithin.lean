/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Order.Filter.Basic

/-!
# Punctured limits in metric spaces

A point is a cluster point of a set if it lies in the closure of the set with
that point removed. The epsilon–delta limit `metricLimitWithin` agrees with
filter convergence along the corresponding punctured neighborhood. At a cluster
point the limit is unique, and it can be tested on sequences in the set that
avoid the point and converge to it.

## References

* Jiří Lebl, *Introduction to Real Analysis*, Volume I, Chapter 7, Section 7.5.
-/

open Filter Topology

universe u v

variable {X : Type u} [PseudoMetricSpace X]
variable {Y : Type v} [PseudoMetricSpace Y]

public section

/-- Every positive-radius ball around `p` meets `S` away from `p`. -/
def metricClusterPoint (p : X) (S : Set X) : Prop :=
  ∀ ε > 0, (Metric.ball p ε ∩ (S \ {p})).Nonempty

/-- A metric cluster point belongs to the closure of `S \ {p}`. -/

theorem metricClusterPoint_iff_mem_closure_diff (p : X) (S : Set X) :
    metricClusterPoint (X := X) p S ↔ p ∈ closure (S \ {p}) := by
  constructor
  · intro hp
    refine (Metric.mem_closure_iff).2 ?_
    intro ε hε
    rcases hp ε hε with ⟨x, hxball, hxSdiff⟩
    refine ⟨x, hxSdiff, ?_⟩
    have : dist x p < ε := by
      simpa [Metric.mem_ball] using hxball
    simpa [dist_comm] using this
  · intro hp ε hε
    rcases (Metric.mem_closure_iff.1 hp) ε hε with ⟨x, hxSdiff, hxdist⟩
    refine ⟨x, ?_, hxSdiff⟩
    have : dist x p < ε := by
      simpa [dist_comm] using hxdist
    simpa [Metric.mem_ball] using this

/-- For metric spaces `(X, d_X)`, `(Y, d_Y)`, subset `S`,
and cluster point `p` of `S`, a function `f : X → Y` has limit `L` at `p`
along `S` when every punctured neighborhood of `p` in `S` is sent within any
`ε`-ball around `L`. If the limit is unique we write `lim_{x → p} f x = L`. -/

def metricLimitWithin (f : X → Y) (S : Set X) (p : X) (L : Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ⦃x : X⦄, x ∈ S → x ≠ p → dist x p < δ → dist (f x) L < ε

/-- The ε-δ limit within a set agrees with mathlib's `Tendsto` along the
punctured neighborhood filter. -/

theorem metricLimitWithin_iff_tendsto (f : X → Y) (S : Set X) (p : X) (L : Y) :
    metricLimitWithin (X := X) (Y := Y) f S p L ↔
      Tendsto f (𝓝[S \ {p}] p) (𝓝 L) := by
  constructor
  · intro h
    refine (Metric.tendsto_nhdsWithin_nhds.2 ?_)
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := h ε hε
    refine ⟨δ, hδpos, ?_⟩
    intro x hxSdiff hxdist
    rcases (by
      simpa [Set.mem_sdiff, Set.mem_singleton_iff] using hxSdiff
      : x ∈ S ∧ x ≠ p) with ⟨hxS, hxne⟩
    exact hδ hxS hxne hxdist
  · intro h ε hε
    obtain ⟨δ, hδpos, hδ⟩ := (Metric.tendsto_nhdsWithin_nhds.1 h) ε hε
    refine ⟨δ, hδpos, ?_⟩
    intro x hxS hxne hxdist
    have hxSdiff : x ∈ S \ {p} := by
      have : x ∈ S ∧ x ≠ p := ⟨hxS, hxne⟩
      simpa [Set.mem_sdiff, Set.mem_singleton_iff] using this
    exact hδ hxSdiff hxdist

/-- If `p` is a cluster point of `S` and a function has a
limit along `S` at `p`, that limit is unique. -/

theorem metricLimitWithin_unique {S : Set X} {p : X} {f : X → Y} {L₁ L₂ : Y}
    [T2Space Y]
    (hp : metricClusterPoint (X := X) p S)
    (h₁ : metricLimitWithin (X := X) (Y := Y) f S p L₁)
    (h₂ : metricLimitWithin (X := X) (Y := Y) f S p L₂) :
    L₁ = L₂ := by
  have h₁' :
      Tendsto f (𝓝[S \ {p}] p) (𝓝 L₁) :=
    (metricLimitWithin_iff_tendsto (f := f) (S := S) (p := p) (L := L₁)).1 h₁
  have h₂' :
      Tendsto f (𝓝[S \ {p}] p) (𝓝 L₂) :=
    (metricLimitWithin_iff_tendsto (f := f) (S := S) (p := p) (L := L₂)).1 h₂
  have hmem : p ∈ closure (S \ {p}) :=
    (metricClusterPoint_iff_mem_closure_diff (p := p) (S := S)).1 hp
  have hnebot : NeBot (𝓝[S \ {p}] p) :=
    (mem_closure_iff_nhdsWithin_neBot (x := p) (s := S \ {p})).1 hmem
  exact tendsto_nhds_unique' (l := 𝓝[S \ {p}] p) (f := f) (a := L₁) (b := L₂) hnebot h₁' h₂'

/-- A function on a subset of a metric space has limit `L` at a
cluster point `p` of the subset exactly when every sequence in the subset
avoiding `p` and converging to `p` has image sequence converging to `L`. -/

lemma metricLimitWithin_iff_tendsto_seq {S : Set X} {p : X} {f : X → Y} {L : Y}
    (hp : metricClusterPoint (X := X) p S) :
    metricLimitWithin (X := X) (Y := Y) f S p L ↔
      ∀ x : ℕ → X, (∀ n, x n ∈ S \ {p}) →
        Tendsto x atTop (𝓝 p) →
        Tendsto (fun n => f (x n)) atTop (𝓝 L) := by
  classical
  have _ : p ∈ closure (S \ {p}) :=
    (metricClusterPoint_iff_mem_closure_diff (p := p) (S := S)).1 hp
  constructor
  · intro hlim x hxmem hxT
    have hT : Tendsto f (𝓝[S \ {p}] p) (𝓝 L) :=
      (metricLimitWithin_iff_tendsto (f := f) (S := S) (p := p) (L := L)).1 hlim
    have hxT' : Tendsto x atTop (𝓝[S \ {p}] p) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hxT
        (Filter.Eventually.of_forall hxmem)
    exact hT.comp hxT'
  · intro hseq
    by_contra hlim
    unfold metricLimitWithin at hlim
    push Not at hlim
    rcases hlim with ⟨ε, hε, hcounter⟩
    have hcounter' :
        ∀ n : ℕ, ∃ x, x ∈ S ∧ x ≠ p ∧ dist x p < 1 / (n + 1 : ℝ) ∧
          ε ≤ dist (f x) L := by
      intro n
      have hpos : 0 < (1 / (n + 1 : ℝ)) := by
        have : 0 < (n + 1 : ℝ) := by
          exact_mod_cast Nat.succ_pos n
        exact one_div_pos.mpr this
      rcases hcounter (1 / (n + 1 : ℝ)) hpos with ⟨x, hxS, hxne, hdist, hfar⟩
      exact ⟨x, hxS, hxne, hdist, hfar⟩
    choose x hx using hcounter'
    have hxmem : ∀ n, x n ∈ S \ {p} := by
      intro n
      rcases hx n with ⟨hxS, hxne, hdist, hfar⟩
      have : x n ∈ S ∧ x n ≠ p := ⟨hxS, hxne⟩
      simpa [Set.mem_sdiff, Set.mem_singleton_iff] using this
    have hxT : Tendsto x atTop (𝓝 p) := by
      refine (Metric.tendsto_atTop.2 ?_)
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, ?_⟩
      intro n hn
      rcases hx n with ⟨hxS, hxne, hdist, hfar⟩
      have hle : (N + 1 : ℝ) ≤ n + 1 := by
        exact_mod_cast (Nat.succ_le_succ hn)
      have hle_div : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast (Nat.succ_pos N)) hle
      have hlt_div : 1 / (n + 1 : ℝ) < δ := lt_of_le_of_lt hle_div hN
      exact lt_trans hdist hlt_div
    have hfxT := hseq x hxmem hxT
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hfxT) ε hε
    have hfar : ε ≤ dist (f (x N)) L := by
      rcases hx N with ⟨hxS, hxne, hdist, hfar⟩
      exact hfar
    have hlt : dist (f (x N)) L < ε := hN N (le_rfl)
    exact (not_lt_of_ge hfar) hlt

end
