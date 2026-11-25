module

public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Max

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

end Set
