/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Compact spaces and compact subspaces

A topological space is compact if every open cover indexed in its universe has a
finite subcover. In a Hausdorff space, a decreasing sequence of nonempty compact
sets has nonempty intersection. A subset of a compact subspace is compact exactly
when it is closed in that subspace.

## References

* Terence Tao, *Analysis II*, Chapter 1, Section 1.5.
-/

@[expose] public section

/-- A topological space is compact if every open cover indexed in its universe has a
finite subcover. -/
theorem compactSpace_of_finite_subcover (Y : Type u) [TopologicalSpace Y]
    (hcover :
      ∀ {ι : Type u} (U : ι → Set Y), (∀ i, IsOpen (U i)) →
        (Set.univ ⊆ ⋃ i, U i) → ∃ s : Finset ι, Set.univ ⊆ ⋃ i ∈ s, U i) :
    CompactSpace Y := by
  refine ⟨isCompact_of_finite_subcover ?_⟩
  intro ι U hUopen hUcover
  exact hcover U hUopen hUcover

/-- A decreasing sequence of nonempty compact sets in a Hausdorff space has nonempty
intersection. -/
theorem IsCompact.nonempty_iInter_of_sequence_nonempty {X : Type*} [TopologicalSpace X]
    [T2Space X] (K : ℕ → Set X) (hKcompact : ∀ n, IsCompact (K n))
    (hKnonempty : ∀ n, (K n).Nonempty) (hmono : ∀ n, K (n + 1) ⊆ K n) :
    (⋂ n, K n).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hmono hKnonempty (hKcompact 0) (fun n => (hKcompact n).isClosed)

/-- A subset of a compact subspace of a Hausdorff space is compact exactly when it is
closed in that subspace. -/
theorem IsCompact.isCompact_iff_isClosed_subtype {X : Type*} [TopologicalSpace X]
    [T2Space X] {Y : Set X} (hY : IsCompact Y) (Z : Set Y) :
    IsCompact Z ↔ IsClosed Z := by
  constructor
  · exact IsCompact.isClosed
  · intro hZ
    exact (isCompact_iff_isCompact_univ.mp hY).of_isClosed_subset hZ (Set.subset_univ _)

end
