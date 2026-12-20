/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Max

/-!
# Monotone sequences of sets

An increasing sequence of sets has its union as its limit, and a decreasing
sequence has its intersection as its limit. Every finite subset of the space
lies in a single stage of an increasing exhaustion. A decreasing sequence
with empty intersection becomes empty once it has passed sufficiently far
beyond a finite stage, and every decreasing sequence with empty intersection
is eventually contained in any given cofinite set.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 1, 2,
  and 19.
-/

public section

namespace Set

universe u

variable {α : Type u}

/-- A sequence of sets `s` increases to `A` if it is monotone with respect to inclusion and its
union is `A`. -/
structure IncreasesTo (s : ℕ → Set α) (A : Set α) : Prop where
  /-- The sequence is increasing with respect to inclusion. -/
  mono : Monotone s
  /-- The union of the sequence is the limiting set `A`. -/
  iUnion_eq : (⋃ n, s n) = A

/-- A monotone sequence of sets increases to its indexed union. -/
def IncreasesTo.ofMonotone {s : ℕ → Set α} (hs : Monotone s) :
    IncreasesTo s (⋃ n, s n) :=
  ⟨hs, rfl⟩

/-- A sequence of sets `s` decreases to `A` if it is antitone with respect to inclusion and its
intersection is `A`. -/
structure DecreasesTo (s : ℕ → Set α) (A : Set α) : Prop where
  /-- The sequence is decreasing with respect to inclusion. -/
  antitone : Antitone s
  /-- The intersection of the sequence is the limiting set `A`. -/
  iInter_eq : (⋂ n, s n) = A

/-- An antitone sequence of sets decreases to its indexed intersection. -/
def DecreasesTo.ofAntitone {s : ℕ → Set α} (hs : Antitone s) :
    DecreasesTo s (⋂ n, s n) :=
  ⟨hs, rfl⟩

/-- A finite set is contained in some stage of a monotone sequence of sets whose union is the
whole space. -/
theorem Finite.subset_exhaustion_stage {J : ℕ → Set α} {s : Set α} (hs : s.Finite)
    (hJ_mono : Monotone J) (hJ_iUnion : (⋃ n, J n) = Set.univ) : ∃ N : ℕ, s ⊆ J N := by
  classical
  -- Every point of the finite set belongs to some stage because the exhaustion covers `α`.
  have hs_subset : s ⊆ ⋃ n, J n := by
    simp [hJ_iUnion]
  obtain ⟨I, hI_finite, hI_cover⟩ := Set.finite_subset_iUnion hs hs_subset
  let T : Finset ℕ := hI_finite.toFinset
  by_cases hT : T.Nonempty
  · refine ⟨T.max' hT, ?_⟩
    intro x hx
    have hx_mem : x ∈ ⋃ i ∈ (↑T : Set ℕ), J i := by
      simpa [T] using hI_cover hx
    rcases mem_iUnion.mp hx_mem with ⟨n, hx_mem⟩
    rcases mem_iUnion.mp hx_mem with ⟨hnT, hxn⟩
    exact hJ_mono (Finset.le_max' T n hnT) hxn
  · refine ⟨0, ?_⟩
    intro x hx
    have hx_mem : x ∈ ⋃ i ∈ (↑T : Set ℕ), J i := by
      simpa [T] using hI_cover hx
    have hT_empty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    simp [hT_empty] at hx_mem

/-- A decreasing sequence of sets with empty intersection is eventually empty if some stage is
finite. -/
theorem eventually_eq_empty_of_antitone_iInter_eq_empty_of_finite
    {s : ℕ → Set α} (hanti : Antitone s) (hInter : (⋂ n, s n) = (∅ : Set α))
    {N : ℕ} (hfinite : (s N).Finite) :
    ∃ M, ∀ n ≥ M, s n = ∅ := by
  have hmono : Monotone (fun n ↦ (s n)ᶜ) := fun _ _ hmn ↦ compl_subset_compl.mpr (hanti hmn)
  have hUnion : (⋃ n, (s n)ᶜ) = (univ : Set α) := by
    rw [← compl_iInter, hInter, compl_empty]
  -- The increasing complements cover the finite stage at some common index.
  obtain ⟨M, hcover⟩ := hfinite.subset_exhaustion_stage hmono hUnion
  refine ⟨max N M, fun n hn ↦ subset_empty_iff.mp ?_⟩
  intro x hx
  have hxN := hanti (le_trans (le_max_left N M) hn) hx
  have hxM := hanti (le_trans (le_max_right N M) hn) hx
  exact (hcover hxN hxM).elim

/-- A decreasing exhaustion of the empty set eventually lies inside any set with finite
complement. -/
theorem DecreasesTo.exists_subset_of_cofinite
    {s : ℕ → Set α} (hs : DecreasesTo s (∅ : Set α))
    {B : Set α} (hBfinite : Bᶜ.Finite) :
    ∃ n, s n ⊆ B := by
  classical
  let t : ℕ → Set α := fun n ↦ s n ∩ Bᶜ
  -- Intersect with the finite complement and use eventual emptiness.
  have hanti : Antitone t := fun _ _ hmn _ hx ↦ ⟨hs.antitone hmn hx.1, hx.2⟩
  have hInter : (⋂ n, t n) = (∅ : Set α) := by
    apply subset_empty_iff.mp
    intro x hx
    have hxInter : x ∈ ⋂ n, s n := mem_iInter.mpr fun n ↦ (mem_iInter.mp hx n).1
    rwa [hs.iInter_eq] at hxInter
  have hfinite : (t 0).Finite := hBfinite.subset fun _ hx ↦ hx.2
  obtain ⟨n, hn⟩ := eventually_eq_empty_of_antitone_iInter_eq_empty_of_finite hanti hInter hfinite
  refine ⟨n, ?_⟩
  intro x hx
  by_contra hxB
  have hxT : x ∈ t n := ⟨hx, hxB⟩
  simp [hn n le_rfl] at hxT

end Set
