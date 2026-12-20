/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Constructions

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

private lemma singleton_intersection_nonempty
    {ι : Type*} [DecidableEq ι] (J : ι → Set ℝ)
    (hpair : ∀ i j : ι, (J i ∩ J j).Nonempty)
    (i : ι) :
    (⋂ j ∈ ({i} : Finset ι), J j).Nonempty := by
  -- A singleton intersection is just `J i`, and `hpair i i` provides a point of `J i`.
  simpa using hpair i i

private lemma pair_intersection_nonempty
    {ι : Type*} [DecidableEq ι] (J : ι → Set ℝ)
    (hpair : ∀ i j : ι, (J i ∩ J j).Nonempty)
    (i j : ι) :
    (⋂ k ∈ ({i, j} : Finset ι), J k).Nonempty := by
  -- Simplifying the finite intersection over `{i, j}` recovers `J i ∩ J j`.
  simpa [Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using hpair i j

private lemma small_intersection_nonempty
    {ι : Type*} (J : ι → Set ℝ)
    (hpair : ∀ i j : ι, (J i ∩ J j).Nonempty) :
    ∀ s : Finset ι, s.card ≤ 2 → (⋂ i ∈ s, J i).Nonempty := by
  classical
  intro s hs
  -- Split the cardinality bound into the only possible cases `0`, `1`, and `2`.
  have hs_cases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by
    omega
  rcases hs_cases with hs_zero | hs_one | hs_two
  · -- The empty subfamily intersects to `univ`.
    simpa [Finset.card_eq_zero.mp hs_zero]
  · -- Rewrite the singleton subfamily and invoke the dedicated helper.
    rcases Finset.card_eq_one.mp hs_one with ⟨i, rfl⟩
    exact singleton_intersection_nonempty J hpair i
  · -- Rewrite the two-point subfamily and use pairwise intersection.
    rcases Finset.card_eq_two.mp hs_two with ⟨i, j, hij, rfl⟩
    exact pair_intersection_nonempty J hpair i j

end ReasLib.Analysis.Convex

/-- A finite family of order-connected real sets has nonempty total intersection if every
pair has nonempty intersection, including each set paired with itself. -/
theorem Set.OrdConnected.nonempty_iInter_of_inter_nonempty
    {ι : Type*} [Finite ι] (J : ι → Set ℝ)
    (hJ : ∀ i, Set.OrdConnected (J i))
    (hpair : ∀ i j : ι, (J i ∩ J j).Nonempty) :
    (⋂ i, J i).Nonempty := by
  classical
  have hConvex : ∀ i : ι, Convex ℝ (J i) := by
    -- Order-connected subsets of `ℝ` are convex.
    intro i
    exact (hJ i).convex
  let indices := (Set.finite_univ (α := ι)).toFinset
  have hHelly :
      (⋂ i ∈ indices, J i).Nonempty := by
    -- Helly reduces the global intersection to intersections of subfamilies of size at most two.
    refine Convex.helly_theorem' (𝕜 := ℝ) (E := ℝ)
      (F := J) (s := indices) ?_ ?_
    · intro i hi
      exact hConvex i
    · intro s hs_sub hs_card
      exact ReasLib.Analysis.Convex.small_intersection_nonempty J hpair s (by simpa using hs_card)
  -- The finite intersection over `Finset.univ` is the same as the total indexed intersection.
  simpa [indices] using hHelly

namespace ReasLib.Analysis.Convex

/-- If the affine-feasible block is empty, Helly already extracts a
subfamily of at most `n + 1` affine constraints with empty common nonpositive sublevel set. -/
theorem exists_small_infeasible_affine_subfamily
    {n : ℕ} {I : Type*}
    (f : I → (Fin n → ℝ) → EReal)
    (I0 : Finset I)
    (hAffine :
      ∀ i : I, i ∈ I0 →
        ∃ a : AffineMap ℝ (Fin n → ℝ) ℝ, ∀ x : Fin n → ℝ, f i x = (a x : EReal))
    (hAempty :
      ({x : Fin n → ℝ | ∀ i : I, i ∈ I0 → f i x ≤ (0 : EReal)} : Set (Fin n → ℝ)) = ∅) :
    ∃ m : ℕ, m ≤ n + 1 ∧
      ∃ idx : Fin m → {i : I // i ∈ I0}, Function.Injective idx ∧
        ¬ ∃ x : Fin n → ℝ, ∀ j : Fin m, f (idx j).1 x ≤ (0 : EReal) := by
  classical
  let C : I → Set (Fin n → ℝ) := fun i => {x | f i x ≤ (0 : EReal)}
  have hConvex : ∀ i ∈ I0, Convex ℝ (C i) := by
    intro i hi
    obtain ⟨a, ha⟩ := hAffine i hi
    simpa [C, Set.preimage, ha] using (convex_Iic (𝕜 := ℝ) (0 : ℝ)).affine_preimage a
  have hEmpty : ¬ (⋂ i ∈ I0, C i).Nonempty := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ {x : Fin n → ℝ | ∀ i : I, i ∈ I0 → f i x ≤ (0 : EReal)} := by
      simpa [C] using hx
    simp [hAempty] at hx'
  have hSmall : ∃ s : Finset I, s ⊆ I0 ∧ s.card ≤ n + 1 ∧
      ¬ (⋂ i ∈ s, C i).Nonempty := by
    by_contra! h
    apply hEmpty
    refine Convex.helly_theorem' hConvex fun s hs hcard => h s hs ?_
    simpa [Module.finrank_fin_fun] using hcard
  obtain ⟨s, hs, hcard, hgap⟩ := hSmall
  let e := s.equivFin.symm
  refine ⟨s.card, hcard, fun j => ⟨(e j).val, hs (e j).property⟩, ?_, ?_⟩
  · intro j k hjk
    exact e.injective (Subtype.ext (congrArg (fun i : {i : I // i ∈ I0} => i.val) hjk))
  · rintro ⟨x, hx⟩
    apply hgap
    refine ⟨x, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    simpa [C, e] using hx (s.equivFin ⟨i, hi⟩)

end ReasLib.Analysis.Convex
