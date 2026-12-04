/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Convex.Radon

/-!
# Helly's theorem for finite families

For a finite family of convex sets in dimension d with empty
intersection and at least d + 1 members, some subfamily of exactly
d + 1 members already has empty intersection. The statement works
over linearly ordered fields and is available for both finite
selections and families indexed by `Fin`.

In one dimension, pairwise intersection ensures a common point for
a finite family of intervals. In real coordinate space, an infeasible
finite system of affine inequalities has an infeasible subsystem of
at most d + 1 inequalities.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Sections 3.14 and 3.18.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 21 and 22.
-/

public section

open Set Module

namespace ReasLib.Analysis.Convex

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]

/-- If a finite selection of convex sets in a finite-dimensional vector space over an ordered
field has empty intersection and contains at least `finrank 𝕜 E + 1` indices, some subset of
exactly `finrank 𝕜 E + 1` indices already has empty intersection. -/
theorem exists_empty_subfamily_of_card_ge {ι : Type*}
    (F : ι → Set E) (s : Finset ι)
    (h_card : finrank 𝕜 E + 1 ≤ s.card)
    (h_convex : ∀ i ∈ s, Convex 𝕜 (F i))
    (h_empty : (⋂ i ∈ s, F i) = ∅) :
    ∃ t : Finset ι, t ⊆ s ∧ t.card = finrank 𝕜 E + 1 ∧ (⋂ i ∈ t, F i) = ∅ := by
  classical
  by_contra h_subfamily
  have h_inter : ∀ t ⊆ s, t.card = finrank 𝕜 E + 1 → (⋂ i ∈ t, F i).Nonempty := by
    intro t hts ht
    by_contra ht_empty
    exact h_subfamily ⟨t, hts, ht, Set.not_nonempty_iff_eq_empty.mp ht_empty⟩
  exact (_root_.Convex.helly_theorem h_card h_convex h_inter).ne_empty h_empty

/-- Helly's theorem in empty-intersection form. For convex sets `F i` indexed by `Fin h` in a
finite-dimensional vector space `E` over an ordered field `𝕜`, if `h ≥ finrank 𝕜 E + 1` and
their total intersection is empty, some `finrank 𝕜 E + 1` indices already have empty
intersection. -/
theorem helly_theorem_empty_subfamily {h : ℕ}
    (F : Fin h → Set E)
    (h_card : finrank 𝕜 E + 1 ≤ h)
    (h_convex : ∀ i, Convex 𝕜 (F i))
    (h_empty : (⋂ i, F i) = ∅) :
    ∃ s : Finset (Fin h), s.card = finrank 𝕜 E + 1 ∧ (⋂ i ∈ s, F i) = ∅ := by
  have h_card' : finrank 𝕜 E + 1 ≤ (Finset.univ : Finset (Fin h)).card := by
    simpa using h_card
  have h_empty' : (⋂ i ∈ (Finset.univ : Finset (Fin h)), F i) = ∅ := by
    simpa using h_empty
  obtain ⟨s, _, hs_card, hs_empty⟩ :=
    exists_empty_subfamily_of_card_ge F Finset.univ h_card' (fun i _ ↦ h_convex i) h_empty'
  exact ⟨s, hs_card, hs_empty⟩

end ReasLib.Analysis.Convex
