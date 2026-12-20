/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RelativeInterior.Regularity
import ReasLib.Analysis.Convex.RelativeInterior.Comparison
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Strong relative interiors of successive differences

For a finite ordered family of convex sets in a real Hilbert space,
subtract the intersection of the preceding sets from each set after
the first. The origin belongs to the strong relative interior of each
such difference under any of several regularity conditions, including
closedness of the differences as linear subspaces or a common relative
interior point in finite dimensions.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and
  Monotone Operator Theory in Hilbert Spaces* (2017), Chapter 6.
-/

public section

open Set Topology
open scoped Pointwise

universe u

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The intersection of the sets preceding the `(i + 2)`-nd term of a finite family. -/
@[expose] def Set.previousIntersection (n : ℕ) (C : Fin (n + 2) → Set H) (i : Fin (n + 1)) : Set H :=
  ⋂ j : Fin i.1.succ, C (Fin.castLT j (Nat.lt_trans j.2 i.succ.isLt))

/-- The Minkowski difference between the `(i + 2)`-nd set and the intersection of its
predecessors. -/
@[expose] def Set.successiveDifference (n : ℕ) (C : Fin (n + 2) → Set H) (i : Fin (n + 1)) : Set H :=
  C i.succ - Set.previousIntersection n C i

/-- The intersection of the strong relative interiors of the successive differences. -/
@[expose] def successiveStrongRelativeInteriorIntersection
    (n : ℕ) (C : Fin (n + 2) → Set H) : Set H :=
  ⋂ i : Fin (n + 1), sri (Set.successiveDifference n C i)

/-- A finite ordered family satisfies successive difference regularity if at least one
of four conditions holds:
* Every successive Minkowski difference is a closed linear subspace.
* All sets in the family are linear subspaces and each sum of a set with the intersection
  of its predecessors is closed, starting with the second set.
* The last set meets the intersection of the interiors of all earlier sets.
* The ambient space is finite-dimensional and the relative interiors of all sets have
  a common point. -/
@[expose] def successiveDifferenceRegularity (n : ℕ) (C : Fin (n + 2) → Set H) : Prop :=
  (∀ i : Fin (n + 1),
      ∃ V : Submodule ℝ H,
        IsClosed (V : Set H) ∧ Set.successiveDifference n C i = (V : Set H)) ∨
    (((∀ i : Fin (n + 2), ∃ V : Submodule ℝ H, C i = (V : Set H)) ∧
        ∀ i : Fin (n + 1), IsClosed (C i.succ + Set.previousIntersection n C i)) ∨
      ((C (Fin.last (n + 1)) ∩ ⋂ i : Fin (n + 1), interior (C (Fin.castSucc i))).Nonempty ∨
        (FiniteDimensional ℝ H ∧ (⋂ i : Fin (n + 2), ri (C i)).Nonempty)))

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- The first prefix intersection is just the first set. -/
private theorem previousIntersection_zero (n : ℕ) (C : Fin (n + 2) → Set H) :
    Set.previousIntersection n C 0 = C 0 := by
  -- The `Fin 1` intersection contains only the index `0`.
  ext x
  constructor
  · intro hx
    exact Set.mem_iInter.mp hx 0
  · intro hx
    rw [Set.previousIntersection, Set.mem_iInter]
    intro j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    exact hx

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- Each longer prefix intersection is obtained by adjoining the next
set to the previous prefix. -/
private theorem previousIntersection_succ (n : ℕ) (C : Fin (n + 2) → Set H) (i : Fin n) :
    Set.previousIntersection n C i.succ =
      Set.previousIntersection n C i.castSucc ∩ C i.castSucc.succ := by
  -- Split the larger finite intersection into the old prefix and the new final factor.
  ext x
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · rw [Set.previousIntersection, Set.mem_iInter]
      intro j
      exact Set.mem_iInter.mp hx j.castSucc
    · exact Set.mem_iInter.mp hx (Fin.last _)
  · rintro ⟨hxprev, hxi⟩
    rw [Set.previousIntersection, Set.mem_iInter] at hxprev ⊢
    intro j
    rcases j.eq_castSucc_or_eq_last with ⟨k, rfl⟩ | rfl
    · exact hxprev k
    · exact hxi

/-- If every set in the family is convex, then every prefix intersection is convex. -/
private theorem previousIntersection_convex (n : ℕ) (C : Fin (n + 2) → Set H)
    (hC_convex : ∀ k, Convex ℝ (C k)) (i : Fin (n + 1)) :
    Convex ℝ (Set.previousIntersection n C i) := by
  -- Convexity is preserved under finite intersections.
  rw [Set.previousIntersection]
  exact convex_iInter fun j => hC_convex _

/-- If all sets in the family are carriers of submodules, so is each prefix intersection. -/
private theorem previousIntersection_eq_iInf_submodule (n : ℕ) (C : Fin (n + 2) → Set H)
    (hsub : ∀ k : Fin (n + 2), ∃ V : Submodule ℝ H, C k = (V : Set H))
    (i : Fin (n + 1)) :
    ∃ V : Submodule ℝ H, Set.previousIntersection n C i = (V : Set H) := by
  classical
  choose V hV using hsub
  -- The prefix intersection is the infimum of the corresponding family of submodules.
  refine ⟨⨅ j : Fin i.1.succ, V (Fin.castLT j (Nat.lt_trans j.2 i.succ.isLt)), ?_⟩
  rw [Set.previousIntersection]
  simp [hV, Submodule.coe_iInf]

omit [InnerProductSpace ℝ H] in
/-- A point lying in the interior of every earlier set also lies in
the interior of each prefix intersection. -/
private theorem mem_interior_previousIntersection_of_common_interior (n : ℕ)
    (C : Fin (n + 2) → Set H) {x : H}
    (hx : x ∈ ⋂ j : Fin (n + 1), interior (C (Fin.castSucc j))) (i : Fin (n + 1)) :
    x ∈ interior (Set.previousIntersection n C i) := by
  -- Rewrite the prefix interior as the interior of a finite intersection and read off each factor.
  rw [Set.previousIntersection, interior_iInter_of_finite, Set.mem_iInter]
  intro j
  have hxj :=
    Set.mem_iInter.mp hx (Fin.castLT j (Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)))
  exact hxj

variable [hComplete : CompleteSpace H]

include hComplete in
/-- For a finite ordered family of convex sets in a finite-dimensional real Hilbert space,
a point in every relative interior lies in the relative interior of every prefix intersection. -/
private theorem mem_relativeInterior_previousIntersection_of_common_relativeInterior (n : ℕ)
    (C : Fin (n + 2) → Set H) (hfd : FiniteDimensional ℝ H)
    (hC_convex : ∀ k, Convex ℝ (C k)) {x : H} (hx : x ∈ ⋂ k : Fin (n + 2), ri (C k))
    (i : Fin (n + 1)) :
    x ∈ ri (Set.previousIntersection n C i) := by
  -- Build the relative interior of each prefix by adjoining one convex set at a time.
  induction i using Fin.induction with
  | zero =>
      simpa [previousIntersection_zero] using Set.mem_iInter.mp hx 0
  | succ i ih =>
      have hxi : x ∈ ri (C i.castSucc.succ) := Set.mem_iInter.mp hx i.castSucc.succ
      have hri_nonempty :
          (ri (Set.previousIntersection n C i.castSucc) ∩ ri (C i.castSucc.succ)).Nonempty :=
        ⟨x, ih, hxi⟩
      have hri_eq :
          ri (Set.previousIntersection n C i.castSucc ∩ C i.castSucc.succ) =
            ri (Set.previousIntersection n C i.castSucc) ∩ ri (C i.castSucc.succ) := by
        exact @Convex.relativeInterior_inter H _ _ hComplete hfd _ _
          (previousIntersection_convex n C hC_convex i.castSucc)
          (hC_convex i.castSucc.succ)
          hri_nonempty
      rw [previousIntersection_succ, hri_eq]
      exact ⟨ih, hxi⟩

include hComplete in
/-- For a finite ordered family of convex sets satisfying successive difference regularity,
the origin belongs to the strong relative interior of the difference at each index. -/
private theorem zero_mem_sri_successiveDifference_at_index_of_regularity (n : ℕ)
    (C : Fin (n + 2) → Set H) (hC_convex : ∀ k, Convex ℝ (C k))
    (hreg : successiveDifferenceRegularity n C) (i : Fin (n + 1)) :
    (0 : H) ∈ sri (Set.successiveDifference n C i) := by
  have hprev_convex : Convex ℝ (Set.previousIntersection n C i) :=
    previousIntersection_convex n C hC_convex i
  rcases hreg with hclosed | hreg
  · rcases hclosed i with ⟨V, hV_closed, hV_eq⟩
    -- Clause (i): the current difference is already a closed linear subspace.
    have hprev_nonempty : (Set.previousIntersection n C i).Nonempty := by
      have hzero : (0 : H) ∈ Set.successiveDifference n C i := by
        simp [hV_eq]
      rcases Set.mem_sub.mp hzero with ⟨x, -, y, hy, _⟩
      exact ⟨y, hy⟩
    have hcurr_nonempty : (C i.succ).Nonempty := by
      have hzero : (0 : H) ∈ Set.successiveDifference n C i := by
        simp [hV_eq]
      rcases Set.mem_sub.mp hzero with ⟨x, hx, y, -, _⟩
      exact ⟨x, hx⟩
    have hpair_regularity :
        strongRelativeInteriorSubImageRegularity (Set.previousIntersection n C i) (C i.succ)
          (ContinuousLinearMap.id ℝ H) := by
      have hS_eq :
          Set.successiveDifference n C i =
            ((Submodule.span ℝ (Set.successiveDifference n C i) : Submodule ℝ H) : Set H) := by
        simp [hV_eq]
      have hS_closed :
          IsClosed
            (((Submodule.span ℝ (Set.successiveDifference n C i) : Submodule ℝ H) : Set H)) := by
        simpa [hV_eq, Submodule.span_eq] using hV_closed
      dsimp [strongRelativeInteriorSubImageRegularity]
      exact Or.inl <| by
        simpa [Set.successiveDifference] using And.intro hS_eq hS_closed
    simpa [Set.successiveDifference] using
      zero_mem_strongRelativeInterior_sub_image_of_regularity
        hprev_nonempty hcurr_nonempty hprev_convex (hC_convex i.succ)
        (ContinuousLinearMap.id ℝ H) hpair_regularity
  · rcases hreg with hsub | hreg
    · rcases hsub with ⟨hsub, hclosed⟩
      rcases hsub i.succ with ⟨Vcurr, hcurr_eq⟩
      rcases previousIntersection_eq_iInf_submodule n C hsub i with ⟨Vprev, hprev_eq⟩
      -- Clause (ii): rewrite both sets as submodules and use the closed-sum hypothesis.
      have hprev_nonempty : (Set.previousIntersection n C i).Nonempty := by
        refine ⟨0, ?_⟩
        simp [hprev_eq]
      have hcurr_nonempty : (C i.succ).Nonempty := by
        refine ⟨0, ?_⟩
        simp [hcurr_eq]
      have hsum_closed :
          IsClosed
            (((Vcurr ⊔ Vprev.map (ContinuousLinearMap.id ℝ H).toLinearMap : Submodule ℝ H) :
                Set H)) := by
        simpa [hcurr_eq, hprev_eq, Submodule.coe_sup, Submodule.map_id] using hclosed i
      have hprev_span_eq :
          Set.previousIntersection n C i =
            ((Submodule.span ℝ (Set.previousIntersection n C i) : Submodule ℝ H) : Set H) := by
        simp [hprev_eq]
      have hcurr_span_eq :
          C i.succ = ((Submodule.span ℝ (C i.succ) : Submodule ℝ H) : Set H) := by
        simp [hcurr_eq]
      have hspan_sum_closed :
          IsClosed
            ((((Submodule.span ℝ (C i.succ)) ⊔
                (Submodule.span ℝ (Set.previousIntersection n C i)).map
                  (ContinuousLinearMap.id ℝ H).toLinearMap : Submodule ℝ H) : Set H)) := by
        simpa [hcurr_eq, hprev_eq, Submodule.span_eq, Submodule.coe_sup, Submodule.map_id] using
          hsum_closed
      have hpair_regularity :
          strongRelativeInteriorSubImageRegularity (Set.previousIntersection n C i) (C i.succ)
            (ContinuousLinearMap.id ℝ H) := by
        dsimp [strongRelativeInteriorSubImageRegularity]
        exact Or.inr <| Or.inl <| ⟨hprev_span_eq, hcurr_span_eq, Or.inl hspan_sum_closed⟩
      simpa [Set.successiveDifference] using
        zero_mem_strongRelativeInterior_sub_image_of_regularity
          hprev_nonempty hcurr_nonempty hprev_convex (hC_convex i.succ)
          (ContinuousLinearMap.id ℝ H) hpair_regularity
    · rcases hreg with hinter | hfd
      · rcases hinter with ⟨x, hxlast, hxcommon⟩
        have hxprev_int : x ∈ interior (Set.previousIntersection n C i) :=
          mem_interior_previousIntersection_of_common_interior n C hxcommon i
        by_cases hi : i = Fin.last n
        · subst hi
          -- Clause (iii), last index: use `C_m ∩ interior (previous prefix)`.
          have hprev_nonempty : (Set.previousIntersection n C (Fin.last n)).Nonempty :=
            ⟨x, interior_subset hxprev_int⟩
          have hcurr_nonempty : (C (Fin.last (n + 1))).Nonempty := ⟨x, hxlast⟩
          have hbranch :
              ((C (Fin.last (n + 1)) ∩
                  interior ((ContinuousLinearMap.id ℝ H) ''
                    Set.previousIntersection n C (Fin.last n))).Nonempty ∨
                (((ContinuousLinearMap.id ℝ H) '' Set.previousIntersection n C (Fin.last n)) ∩
                    interior (C (Fin.last (n + 1)))).Nonempty) := by
            left
            refine ⟨x, hxlast, ?_⟩
            simpa using hxprev_int
          have hpair_regularity :
              strongRelativeInteriorSubImageRegularity (Set.previousIntersection n C (Fin.last n))
                (C (Fin.last (n + 1))) (ContinuousLinearMap.id ℝ H) := by
            dsimp [strongRelativeInteriorSubImageRegularity]
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl hbranch
          simpa [Set.successiveDifference] using
            zero_mem_strongRelativeInterior_sub_image_of_regularity
              hprev_nonempty hcurr_nonempty
              (previousIntersection_convex n C hC_convex (Fin.last n))
              (hC_convex (Fin.last (n + 1))) (ContinuousLinearMap.id ℝ H) hpair_regularity
        · -- Clause (iii), non-last index: use `(previous prefix) ∩ interior (next set)`.
          have hi_succ_ne_last : i.succ ≠ Fin.last (n + 1) := by
            intro hi_succ
            apply hi
            apply Fin.ext
            exact Nat.succ.inj (by simpa using congrArg Fin.val hi_succ)
          rcases Fin.eq_castSucc_of_ne_last hi_succ_ne_last with ⟨j, hj⟩
          have hcurr_int : x ∈ interior (C i.succ) := by
            have hxj := Set.mem_iInter.mp hxcommon j
            simpa [hj] using hxj
          have hprev_nonempty : (Set.previousIntersection n C i).Nonempty :=
            ⟨x, interior_subset hxprev_int⟩
          have hcurr_nonempty : (C i.succ).Nonempty := ⟨x, interior_subset hcurr_int⟩
          have hbranch :
              ((C i.succ ∩ interior ((ContinuousLinearMap.id ℝ H) ''
                  Set.previousIntersection n C i)).Nonempty ∨
                (((ContinuousLinearMap.id ℝ H) '' Set.previousIntersection n C i) ∩
                    interior (C i.succ)).Nonempty) := by
            right
            refine ⟨x, ?_, hcurr_int⟩
            exact ⟨x, interior_subset hxprev_int, rfl⟩
          have hpair_regularity :
              strongRelativeInteriorSubImageRegularity (Set.previousIntersection n C i) (C i.succ)
                (ContinuousLinearMap.id ℝ H) := by
            dsimp [strongRelativeInteriorSubImageRegularity]
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl hbranch
          simpa [Set.successiveDifference] using
            zero_mem_strongRelativeInterior_sub_image_of_regularity
              hprev_nonempty hcurr_nonempty hprev_convex (hC_convex i.succ)
              (ContinuousLinearMap.id ℝ H) hpair_regularity
      · rcases hfd.2 with ⟨x, hxri⟩
        -- Clause (iv): finite-dimensionality plus common relative-interior membership.
        have hxprev_ri : x ∈ ri (Set.previousIntersection n C i) :=
          mem_relativeInterior_previousIntersection_of_common_relativeInterior
            n C hfd.1 hC_convex hxri i
        have hcurr_ri : x ∈ ri (C i.succ) := Set.mem_iInter.mp hxri i.succ
        have hprev_nonempty : (Set.previousIntersection n C i).Nonempty :=
          ⟨x, (Set.mem_relativeInterior_iff.mp hxprev_ri).1⟩
        have hcurr_nonempty : (C i.succ).Nonempty :=
          ⟨x, (Set.mem_relativeInterior_iff.mp hcurr_ri).1⟩
        have hbranch :
            (FiniteDimensional ℝ H ∧
              (ri (C i.succ) ∩
                ri ((ContinuousLinearMap.id ℝ H) '' Set.previousIntersection n C i)).Nonempty) := by
          refine ⟨hfd.1, ?_⟩
          refine ⟨x, hcurr_ri, ?_⟩
          simpa using hxprev_ri
        have hpair_regularity :
            strongRelativeInteriorSubImageRegularity (Set.previousIntersection n C i) (C i.succ)
              (ContinuousLinearMap.id ℝ H) := by
          dsimp [strongRelativeInteriorSubImageRegularity]
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
            hbranch
        simpa [Set.successiveDifference] using
          zero_mem_strongRelativeInterior_sub_image_of_regularity
            hprev_nonempty hcurr_nonempty hprev_convex (hC_convex i.succ)
            (ContinuousLinearMap.id ℝ H) hpair_regularity

include hComplete in
/-- For a finite ordered family of convex sets in a real Hilbert space, successive difference
regularity puts the origin in the strong relative interior of every Minkowski difference
between a set and the intersection of its predecessors. -/
theorem zero_mem_sri_successiveDifferences_of_regularity
    (n : ℕ) (C : Fin (n + 2) → Set H) (hC_convex : ∀ i, Convex ℝ (C i))
    (hreg : successiveDifferenceRegularity n C) :
    (0 : H) ∈ successiveStrongRelativeInteriorIntersection n C := by
  rw [successiveStrongRelativeInteriorIntersection, Set.mem_iInter]
  intro i
  exact zero_mem_sri_successiveDifference_at_index_of_regularity n C hC_convex hreg i

end
