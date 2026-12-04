/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

module

public import ReasLib.Optimization.IntegerProgramming.SignedFlowCover
public import ReasLib.Analysis.Convex.Polyhedral
import ReasLib.Optimization.IntegerProgramming.FlowCoverFacet
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Facets from signed lifted flow-cover inequalities

For a signed flow set with positive budget and capacities, a head cover
gives a valid lifted inequality defining a facet when its positive excess
is smaller than some head-cover capacity and every lifted tail capacity.
The proof starts with the tail coordinates fixed to zero and releases the
tail coordinates in stages, tracking the affine dimensions of the tight
faces as variables are released and lifted.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.7.
-/

public section

open scoped BigOperators

namespace SignedFlowCover

variable {n : ℕ}

/-- For nonnegative capacities, a nonempty head flow cover of total capacity `b + lam` with a
member whose capacity exceeds `lam` yields a valid zero-tail inequality and a facet of the
zero-tail hull. -/
theorem stageFace_empty_valid_and_isFacet
    (k : ℕ)
    (b : ℝ) (a : Fin n → ℝ)
    (C : Finset (Fin n)) (lam : ℝ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hCnonempty : C.Nonempty)
    (hCsub : ∀ ⦃j : Fin n⦄, j ∈ C → j.1 < k)
    (hmax : ∃ j ∈ C, lam < a j)
    (hcover : C.sum a = b + lam) :
    (∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
        p ∈ convexHull ℝ (stageSet k b a ∅) →
          stageValue a C ∅ ∅ lam p ≤ b) ∧
      IsFacetOf
        (convexHull ℝ (stageSet k b a ∅))
        (stageFace k b a C ∅ ∅ lam) := by
  let a0 : Fin n → ℝ := fun j ↦ if j.1 < k then a j else 0
  have ha0_nonneg : ∀ j, 0 ≤ a0 j := by
    intro j
    by_cases hj : j.1 < k
    · simpa [a0, hj] using ha_nonneg j
    · simp [a0, hj]
  have hcover0 : C.sum a0 = b + lam := by
    -- The truncated capacities agree with `a` on the flow cover `C`.
    calc
      C.sum a0 = C.sum a := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        simp [a0, hCsub hj]
      _ = b + lam := hcover
  have hlam_max0 : lam < C.sup' hCnonempty a0 := by
    rcases hmax with ⟨j, hjC, hjlt⟩
    refine (Finset.lt_sup'_iff hCnonempty).2 ?_
    refine ⟨j, hjC, ?_⟩
    simpa [a0, hCsub hjC] using hjlt
  have hfacet0 :
      flow_cover_inequality_facet_defining a0 b C :=
    flow_cover_zero_lifting_facet_defining_of_lt_max
      b a0 C lam ha0_nonneg hCnonempty hcover0
      (by linarith [IsFlowCover.sum_gt_budget hC, hcover]) hlam_max0
  rw [flow_cover_inequality_facet_defining_iff] at hfacet0
  constructor
  · intro p hp
    have hp0 : p ∈ convexHull ℝ (single_node_flow_set a0 b) := by
      -- Transport the staged ambient point to the canonical zero-tail single-node owner.
      simpa [stageSet_empty_eq_singleNodeFlowSet k b a ha_nonneg] using hp
    have hvalid0 := hfacet0.1 hp0
    -- The staged value is the canonical flow-cover value on the truncated owner.
    simpa [stageValue_empty_eq_flowCoverValue k b a C lam hCsub hcover]
      using hvalid0
  · -- The zero-tail face is literally the canonical face after the same normalization.
    simpa [stageSet_empty_eq_singleNodeFlowSet k b a ha_nonneg,
      stageFace_empty_eq_flowCoverFace k b a C lam ha_nonneg hCsub hcover] using
      hfacet0.2

/-- For nonnegative capacities, a head flow cover of total capacity `b + lam` and positive
excess `lam`, saturating the cover except for a reduction of `lam` at `j0 ∈ C` gives
a tight point whenever `a j0 > lam`. It stays tight at every unlifted release stage
since all tail flows are zero. -/
theorem anchorPoint_mem_stageFace
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C S : Finset (Fin n)) (lam : ℝ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hCsub : ∀ ⦃j : Fin n⦄, j ∈ C → j.1 < k)
    (hSsub : ∀ ⦃j : Fin n⦄, j ∈ S → k ≤ j.1)
    (hcover : C.sum a = b + lam)
    (hlam_pos : 0 < lam)
    {j0 : Fin n}
    (hj0C : j0 ∈ C)
    (hj0lt : lam < a j0) :
    ((fun j ↦ if j ∈ C then 1 else 0),
        fun j ↦ (if j ∈ C then a j else 0) - if j = j0 then lam else 0) ∈
      stageFace k b a C S ∅ lam := by
  let a0 : Fin n → ℝ := fun j ↦ if j.1 < k then a j else 0
  let pAnchor : (Fin n → ℝ) × (Fin n → ℝ) :=
    ((fun j ↦ if j ∈ C then 1 else 0),
      fun j ↦ (if j ∈ C then a j else 0) - if j = j0 then lam else 0)
  have ha0_nonneg : ∀ j, 0 ≤ a0 j := by
    intro j
    by_cases hj : j.1 < k
    · simpa [a0, hj] using ha_nonneg j
    · simp [a0, hj]
  have hcover0 : C.sum a0 = b + lam := by
    -- The truncated capacity vector agrees with `a` on the cover `C`.
    calc
      C.sum a0 = C.sum a := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        simp [a0, hCsub hj]
      _ = b + lam := hcover
  have hC0 : IsFlowCover a0 b C := by
    -- The same cover sum still exceeds `b` after truncating only the noncover tails.
    rw [isFlowCover_iff]
    calc
      b < b + lam := by linarith
      _ = C.sum a0 := hcover0.symm
  have hj0lt0 : flow_cover_excess a0 b C < a0 j0 := by
    -- The distinguished anchor remains the unique cover coordinate whose slack absorbs `lam`.
    calc
      flow_cover_excess a0 b C = lam :=
        flow_cover_excess_eq_of_sum_eq_add a0 b lam C hcover0
      _ < a j0 := hj0lt
      _ = a0 j0 := by
        simp [a0, hCsub hj0C]
  have hbase : pAnchor ∈ stageFace k b a C ∅ ∅ lam := by
    have hbase0 :
        pAnchor ∈ flow_cover_face a0 b C := by
      -- Transport the anchor through the zero-tail face identity.
      have hbase0' :
          ((fun j ↦ if j ∈ C then 1 else 0),
              fun j ↦ (if j ∈ C then a0 j else 0) - if j = j0 then lam else 0) ∈
            flow_cover_face a0 b C := by
        simpa [flow_cover_excess_eq_of_sum_eq_add a0 b lam C hcover0] using
          (flow_cover_anchor_point_mem_face a0 b C ha0_nonneg hC0 hj0C hj0lt0)
      have hanchor_eq :
          ((fun j ↦ if j ∈ C then 1 else 0),
              fun j ↦ (if j ∈ C then a0 j else 0) - if j = j0 then lam else 0) = pAnchor := by
        apply Prod.ext
        · funext j
          simp [pAnchor]
        · funext j
          by_cases hj : j ∈ C
          · have hjHead : j.1 < k := hCsub hj
            simp [pAnchor, a0, hj, hjHead]
          · simp [pAnchor, a0, hj]
      exact hanchor_eq ▸ hbase0'
    simpa [stageFace_empty_eq_flowCoverFace k b a C lam ha_nonneg hCsub hcover,
      pAnchor, a0] using hbase0
  rcases (mem_stageFace_iff k b a C ∅ ∅ lam pAnchor).mp hbase with ⟨hconv0, hEq0⟩
  have hstageSubset :
      stageSet k b a ∅ ⊆ stageSet k b a S := by
    intro p hp
    rcases (mem_stageSet_iff k b a ∅ p).mp hp with ⟨hpT, hfreeze⟩
    refine (mem_stageSet_iff k b a S p).mpr ⟨hpT, ?_⟩
    intro j hjtail hjS
    exact hfreeze j hjtail (by simp)
  have hconvS : pAnchor ∈ convexHull ℝ (stageSet k b a S) := by
    exact convexHull_mono hstageSubset hconv0
  have hzeroReleased : ∀ j ∈ S, pAnchor.2 j = 0 := by
    intro j hjS
    have hjtail : k ≤ j.1 := hSsub hjS
    have hjC : j ∉ C := by
      intro hj
      exact not_le_of_gt (hCsub hj) hjtail
    have hj0 : j ≠ j0 := by
      intro hEq
      subst hEq
      exact hjC hj0C
    -- Released tails are still zero at the transported anchor point.
    simp [pAnchor, hjC, hj0]
  have hEqS :
      stageValue a C S ∅ lam pAnchor = b := by
    -- The stage value is unchanged because the released-tail part is still zero.
    rw [stageValue_eq_empty_of_released_zero a C S lam pAnchor hzeroReleased]
    exact hEq0
  exact (mem_stageFace_iff k b a C S ∅ lam pAnchor).mpr ⟨hconvS, hEqS⟩

/-- For positive capacities and excess `lam`, a newly released tail `i` can carry positive
flow `min (a i) lam` at a tight point of the unlifted stage. The same amount is added
to the head cover coordinate `j0` whose capacity exceeds the excess. -/
theorem coupledPoint_mem_stageFace_insert_released
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C S : Finset (Fin n)) (lam : ℝ)
    (ha : ∀ j, 0 < a j)
    (hCsub : ∀ ⦃j : Fin n⦄, j ∈ C → j.1 < k)
    (hSsub : ∀ ⦃j : Fin n⦄, j ∈ S → k ≤ j.1)
    (hcover : C.sum a = b + lam)
    (hlam_pos : 0 < lam)
    {j0 i : Fin n}
    (hj0C : j0 ∈ C)
    (hj0lt : lam < a j0)
    (hiS : i ∉ S)
    (htail : k ≤ i.1) :
    let p : (Fin n → ℝ) × (Fin n → ℝ) :=
      ((fun j ↦ if j = i then 1 else if j ∈ C then 1 else 0),
        fun j ↦
          if j = j0 then a j0 - lam + min (a i) lam
          else if j = i then min (a i) lam
          else if j ∈ C.erase j0 then a j else 0)
    p ∈ stageFace k b a C (insert i S) ∅ lam ∧ 0 < p.2 i := by
  let t : ℝ := min (a i) lam
  let p : (Fin n → ℝ) × (Fin n → ℝ) :=
    ((fun j ↦ if j = i then 1 else if j ∈ C then 1 else 0),
      fun j ↦
        if j = j0 then a j0 - lam + t
        else if j = i then t
        else if j ∈ C.erase j0 then a j else 0)
  suffices hp : p ∈ stageFace k b a C (insert i S) ∅ lam ∧ 0 < p.2 i by
    simpa [p, t] using hp
  have hiC : i ∉ C := by
    intro hiC
    exact not_le_of_gt (hCsub hiC) htail
  have hij0 : i ≠ j0 := by
    intro hEq
    subst hEq
    exact hiC hj0C
  have ht_pos : 0 < t := by
    -- The coupled released flow is the positive minimum of the tail capacity and `lam`.
    exact lt_min (ha i) hlam_pos
  have ht_nonneg : 0 ≤ t := ht_pos.le
  have ht_le_ai : t ≤ a i := min_le_left _ _
  have ht_le_lam : t ≤ lam := min_le_right _ _
  have hp_stageSet : p ∈ stageSet k b a (insert i S) := by
    refine (mem_stageSet_iff k b a (insert i S) p).mpr ?_
    refine ⟨(mem_flowSet_iff k b a p).mpr ?_, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji
        simp [p, hiC]
      · by_cases hjC : j ∈ C
        · simp [p, hji, hjC]
        · simp [p, hji, hjC]
    · intro j
      by_cases hj0 : j = j0
        -- The anchor flow stays nonnegative because the anchor slack is positive.
      · have hslack : 0 ≤ a j0 - lam := by
          linarith [hj0lt]
        have hnonneg : 0 ≤ a j0 - lam + t := by
          linarith
        simpa [p, hj0] using hnonneg
      · by_cases hji : j = i
        · subst hji
          simpa [p, hij0] using ht_nonneg
        · by_cases hj : j ∈ C.erase j0
          · have hjC : j ∈ C := (Finset.mem_erase.mp hj).2
            have hji' : j ≠ i := by
              intro hEq
              subst hEq
              exact hiC hjC
            exact (by simpa [p, hj0, hji', hj] using (ha j).le)
          · simp [p, hj0, hji, hj]
    · have hsumC :
          ∑ j ∈ C, p.2 j = C.sum a - lam + t := by
        have hrest :
            ∑ j ∈ C.erase j0, p.2 j = ∑ j ∈ C.erase j0, a j := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          have hj0 : j ≠ j0 := (Finset.mem_erase.mp hj).1
          have hjC : j ∈ C := (Finset.mem_erase.mp hj).2
          have hji : j ≠ i := by
            intro hEq
            subst hEq
            exact hiC hjC
          simp [p, hj0, hji, hj]
        calc
          ∑ j ∈ C, p.2 j
              = p.2 j0 + ∑ j ∈ C.erase j0, p.2 j := by
                  simpa [add_comm] using
                    (Finset.sum_erase_add (s := C) (f := fun j ↦ p.2 j) hj0C).symm
          _ = p.2 j0 + ∑ j ∈ C.erase j0, a j := by
                rw [hrest]
          _ = (a j0 - lam + t) + ∑ j ∈ C.erase j0, a j := by
                simp [p]
          _ = C.sum a - lam + t := by
                rw [← Finset.sum_erase_add (s := C) (f := a) hj0C]
                ring
      have hheadEq :
          ∑ j ∈ headIndices k, p.2 j = ∑ j ∈ C, p.2 j := by
        have hCsubset : C ⊆ headIndices k := by
          intro j hj
          exact (mem_headIndices_iff k j).2 (hCsub hj)
        calc
          ∑ j ∈ headIndices k, p.2 j
              = ∑ j ∈ C, p.2 j + ∑ j ∈ headIndices k \ C, p.2 j := by
                  simpa [add_comm] using
                    (Finset.sum_sdiff
                      (s₁ := C)
                      (s₂ := headIndices k)
                      (f := fun j ↦ p.2 j)
                      hCsubset).symm
          _ = ∑ j ∈ C, p.2 j := by
                have hzero :
                    ∑ j ∈ headIndices k \ C, p.2 j = 0 := by
                  refine Finset.sum_eq_zero ?_
                  intro j hj
                  have hjHead : j.1 < k := by
                    exact (mem_headIndices_iff k j).mp
                      ((Finset.mem_sdiff.mp hj).1)
                  have hjC : j ∉ C := (Finset.mem_sdiff.mp hj).2
                  have hji : j ≠ i := by
                    intro hEq
                    subst hEq
                    exact not_lt_of_ge htail hjHead
                  have hj0' : j ≠ j0 := by
                    intro hEq
                    subst hEq
                    exact hjC hj0C
                  simp [p, hji, hjC, hj0']
                rw [hzero, add_zero]
      have htailEq :
          ∑ j ∈ tailIndices k, p.2 j = t := by
        have hiTail : i ∈ tailIndices k :=
          (mem_tailIndices_iff k i).2 htail
        rw [Finset.sum_eq_single i]
        · simp [p, hij0]
        · intro j hj hji
          have hjC : j ∉ C := by
            intro hjC
            exact not_le_of_gt (hCsub hjC)
              ((mem_tailIndices_iff k j).mp hj)
          have hj0 : j ≠ j0 := by
            intro hEq
            subst hEq
            exact hjC hj0C
          simp [p, hj0, hji, hjC]
        · intro hiNotTail
          exact False.elim (hiNotTail hiTail)
      -- The added tail flow is mirrored on the anchor, so the mixed balance stays tight.
      calc
        (∑ j ∈ headIndices k, p.2 j) -
            ∑ j ∈ tailIndices k, p.2 j
            = (C.sum a - lam + t) - t := by rw [hheadEq, hsumC, htailEq]
        _ = b := by
          rw [hcover]
          ring
        _ ≤ b := le_rfl
    · intro j
      by_cases hji : j = i
      · subst hji
        simpa [p, hij0] using ht_le_ai
      · by_cases hj0 : j = j0
        · have hslack : a j0 - lam + t ≤ a j0 := by
            linarith
          simpa [p, hj0, hj0C, hij0] using hslack
        · by_cases hj : j ∈ C.erase j0
          · have hjC : j ∈ C := (Finset.mem_erase.mp hj).2
            simp [p, hji, hj0, hj, hjC]
          · have hjC : j ∉ C := by
              intro hjC
              exact hj (by simp [hj0, hjC])
            simp [p, hji, hj0, hj, hjC]
    · intro j hjtail hjNotReleased
      have hji : j ≠ i := by
        intro hEq
        subst hEq
        exact hjNotReleased (by simp)
      have hjC : j ∉ C := by
        intro hjC
        exact not_le_of_gt (hCsub hjC) hjtail
      have hj0 : j ≠ j0 := by
        intro hEq
        subst hEq
        exact hjC hj0C
      have hj : j ∉ C.erase j0 := by simp [hjC, hj0]
      -- Unreleased tail coordinates are still frozen to zero in the explicit witness.
      simp [p, hji, hj0, hj]
  have hzeroS : ∀ j ∈ S, p.2 j = 0 := by
    intro j hjS
    have hjtail : k ≤ j.1 := hSsub hjS
    have hji : j ≠ i := by
      intro hEq
      subst hEq
      exact hiS hjS
    have hjC : j ∉ C := by
      intro hjC
      exact not_le_of_gt (hCsub hjC) hjtail
    have hj0 : j ≠ j0 := by
      intro hEq
      subst hEq
      exact hjC hj0C
    have hj : j ∉ C.erase j0 := by simp [hjC, hj0]
    -- Previously released tails stay at zero in the coupled witness as well.
    simp [p, hji, hj0, hj]
  have hsumReleased :
      ∑ j ∈ insert i S, p.2 j = t := by
    have hsumS : ∑ j ∈ S, p.2 j = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      exact hzeroS j hj
    -- The only positive released-tail contribution comes from the newly released coordinate `i`.
    rw [Finset.sum_insert hiS, hsumS]
    simp [p, hij0]
  have hsumC :
      ∑ j ∈ C, p.2 j = C.sum a - lam + t := by
    have hrest :
        ∑ j ∈ C.erase j0, p.2 j = ∑ j ∈ C.erase j0, a j := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj0 : j ≠ j0 := (Finset.mem_erase.mp hj).1
      have hjC : j ∈ C := (Finset.mem_erase.mp hj).2
      have hji : j ≠ i := by
        intro hEq
        subst hEq
        exact hiC hjC
      simp [p, hj0, hji, hj]
    calc
      ∑ j ∈ C, p.2 j
          = p.2 j0 + ∑ j ∈ C.erase j0, p.2 j := by
              simpa [add_comm] using
                (Finset.sum_erase_add (s := C) (f := fun j ↦ p.2 j) hj0C).symm
      _ = p.2 j0 + ∑ j ∈ C.erase j0, a j := by
            rw [hrest]
      _ = (a j0 - lam + t) + ∑ j ∈ C.erase j0, a j := by
            simp [p]
      _ = C.sum a - lam + t := by
            rw [← Finset.sum_erase_add (s := C) (f := a) hj0C]
            ring
  have hvalueEq : stageValue a C (insert i S) ∅ lam p = b := by
    have hsumReleased' :
        ∑ j ∈ insert i S \ ∅, p.2 j = t := by
      simpa using hsumReleased
    have hpenalty :
        ∑ j ∈ C, max (a j - lam) 0 * (1 - p.1 j) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      simp [p, hj, hiC]
    -- The stage value is the cover sum `b + t` minus the released-tail sum `t`.
    rw [stageValue, hsumC, hsumReleased', hpenalty, hcover]
    ring
  refine ⟨(mem_stageFace_iff k b a C (insert i S) ∅ lam p).mpr ?_, ?_⟩
  · -- The explicit coupled point belongs to the new stage set, hence to its convex hull.
    exact ⟨subset_convexHull ℝ _ hp_stageSet, hvalueEq⟩
  · -- The released coordinate is strictly positive by construction.
    simpa [p, t, hij0] using ht_pos

/-- After releasing and lifting a new tail `i`, each flow level `lam ≤ t ≤ a i` at that
coordinate gives a tight point by selecting and saturating all head cover coordinates
and setting the new tail selector to one. -/
theorem liftedPoint_mem_stageFace
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C S L : Finset (Fin n)) (lam t : ℝ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hCsub : ∀ ⦃j : Fin n⦄, j ∈ C → j.1 < k)
    (hSsub : ∀ ⦃j : Fin n⦄, j ∈ S → k ≤ j.1)
    (hLsub : L ⊆ S)
    (hcover : C.sum a = b + lam)
    (hlam_nonneg : 0 ≤ lam)
    {i : Fin n}
    (hiS : i ∉ S)
    (hiTail : k ≤ i.1)
    (htLower : lam ≤ t)
    (htUpper : t ≤ a i) :
    let p : (Fin n → ℝ) × (Fin n → ℝ) :=
      ((fun j ↦ if j = i then 1 else if j ∈ C then 1 else 0),
        fun j ↦ if j = i then t else if j ∈ C then a j else 0)
    p ∈ stageFace k b a C (insert i S) (insert i L) lam := by
  classical
  let p : (Fin n → ℝ) × (Fin n → ℝ) :=
    ((fun j ↦ if j = i then 1 else if j ∈ C then 1 else 0),
      fun j ↦ if j = i then t else if j ∈ C then a j else 0)
  have hiC : i ∉ C := by
    intro hi
    exact not_le_of_gt (hCsub hi) hiTail
  have hiL : i ∉ L := fun hi ↦ hiS (hLsub hi)
  have htNonneg : 0 ≤ t := le_trans hlam_nonneg htLower
  have hInsertSub : ∀ ⦃j : Fin n⦄, j ∈ insert i S → k ≤ j.1 := by
    intro j hj
    rcases Finset.mem_insert.mp hj with hji | hjS
    · simpa [hji] using hiTail
    · exact hSsub hjS
  have hsumC : ∑ j ∈ C, p.2 j = C.sum a := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hji : j ≠ i := by
      intro hEq
      subst hEq
      exact hiC hj
    simp [p, hji, hj]
  have hpStage : p ∈ stageSet k b a (insert i S) := by
    refine (mem_stageSet_iff k b a (insert i S) p).mpr ⟨?_, ?_⟩
    refine (mem_flowSet_iff k b a p).mpr ⟨?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · simp [p, hji]
      · by_cases hjC : j ∈ C
        · simp [p, hji, hjC]
        · simp [p, hji, hjC]
    · intro j
      by_cases hji : j = i
      · simpa [p, hji] using htNonneg
      · by_cases hjC : j ∈ C
        · simpa [p, hji, hjC] using ha_nonneg j
        · simp [p, hji, hjC]
    · have hCsubset : C ⊆ headIndices k := by
        intro j hj
        exact (mem_headIndices_iff k j).2 (hCsub hj)
      have hheadEq :
          ∑ j ∈ headIndices k, p.2 j = C.sum a := by
        calc
          ∑ j ∈ headIndices k, p.2 j =
              (∑ j ∈ C, p.2 j) +
                ∑ j ∈ headIndices k \ C, p.2 j := by
                  simpa [add_comm] using
                    (Finset.sum_sdiff
                      (s₁ := C)
                      (s₂ := headIndices k)
                      (f := fun j ↦ p.2 j)
                      hCsubset).symm
          _ = C.sum a := by
            rw [hsumC]
            have hzero :
                ∑ j ∈ headIndices k \ C, p.2 j = 0 := by
              refine Finset.sum_eq_zero ?_
              intro j hj
              have hjC : j ∉ C := (Finset.mem_sdiff.mp hj).2
              have hjHead : j.1 < k :=
                (mem_headIndices_iff k j).mp (Finset.mem_sdiff.mp hj).1
              have hji : j ≠ i := by
                intro hEq
                subst hEq
                exact not_lt_of_ge hiTail hjHead
              simp [p, hji, hjC]
            rw [hzero, add_zero]
      have hiTailMem : i ∈ tailIndices k :=
        (mem_tailIndices_iff k i).2 hiTail
      have htailEq :
          ∑ j ∈ tailIndices k, p.2 j = t := by
        rw [Finset.sum_eq_single i]
        · simp [p]
        · intro j hj hji
          have hjC : j ∉ C := by
            intro hjC
            exact not_le_of_gt (hCsub hjC)
              ((mem_tailIndices_iff k j).mp hj)
          simp [p, hji, hjC]
        · intro hiNotTail
          exact False.elim (hiNotTail hiTailMem)
      rw [hheadEq, htailEq, hcover]
      linarith
    · intro j
      by_cases hji : j = i
      · subst hji
        simpa [p] using htUpper
      · by_cases hjC : j ∈ C
        · simp [p, hji, hjC]
        · simp [p, hji, hjC]
    · intro j hjTail hjNotInsert
      have hji : j ≠ i := by
        intro hEq
        subst hEq
        exact hjNotInsert (Finset.mem_insert_self j S)
      have hjC : j ∉ C := by
        intro hjC
        exact not_le_of_gt (hCsub hjC) hjTail
      simp [p, hji, hjC]
  have hreleasedZero :
      ∑ j ∈ insert i S \ insert i L, p.2 j = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j hj
    have hjData := Finset.mem_sdiff.mp hj
    have hji : j ≠ i := by
      intro hEq
      subst hEq
      exact hjData.2 (Finset.mem_insert_self j L)
    have hjTail : k ≤ j.1 := hInsertSub hjData.1
    have hjC : j ∉ C := by
      intro hjC
      exact not_le_of_gt (hCsub hjC) hjTail
    simp [p, hji, hjC]
  have hpenaltyZero :
      ∑ j ∈ C, max (a j - lam) 0 * (1 - p.1 j) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro j hj
    have hji : j ≠ i := by
      intro hEq
      subst hEq
      exact hiC hj
    simp [p, hji, hj]
  have hliftedSum :
      ∑ j ∈ insert i L, lam * p.1 j = lam := by
    rw [Finset.sum_insert hiL]
    have hsumL : ∑ j ∈ L, lam * p.1 j = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      have hjTail : k ≤ j.1 := hSsub (hLsub hj)
      have hjC : j ∉ C := by
        intro hjC
        exact not_le_of_gt (hCsub hjC) hjTail
      have hji : j ≠ i := by
        intro hEq
        subst hEq
        exact hiL hj
      simp [p, hji, hjC]
    rw [hsumL]
    simp [p]
  have hvalue : stageValue a C (insert i S) (insert i L) lam p = b := by
    -- On this point the full cover contributes `b + lam`, while the lifted selector pays `lam`.
    rw [stageValue, hsumC, hreleasedZero, hpenaltyZero, hliftedSum, hcover]
    ring
  -- The explicit mixed-integer point therefore lies on the new equality face.
  exact (mem_stageFace_iff k b a C (insert i S) (insert i L) lam p).mpr
    ⟨subset_convexHull ℝ _ hpStage, hvalue⟩

/-- With positive budget and capacities and releases confined to the tail, the direction
of the affine span of the stage hull is the subspace of flows vanishing on unreleased tails. -/
theorem stageSet_affineSpan_direction
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n))
    (hb : 0 < b)
    (ha : ∀ j, 0 < a j)
    (hSsub : ∀ ⦃j : Fin n⦄, j ∈ S → k ≤ j.1) :
    (affineSpan ℝ (convexHull ℝ (stageSet k b a S))).direction =
      stageCoordinateSubmodule k S := by
  classical
  let P : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    convexHull ℝ (stageSet k b a S)
  let D : Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (affineSpan ℝ P).direction
  have hzeroP : ((0, 0) : (Fin n → ℝ) × (Fin n → ℝ)) ∈ P := by
    exact subset_convexHull ℝ _ (zero_mem_stageSet k b a S hb.le)
  have hzeroAff :
      ((0, 0) : (Fin n → ℝ) × (Fin n → ℝ)) ∈ affineSpan ℝ P :=
    subset_affineSpan ℝ _ hzeroP
  have hxBasis :
      ∀ i : Fin n,
        ((Pi.single i (1 : ℝ), 0) : (Fin n → ℝ) × (Fin n → ℝ)) ∈ D := by
    intro i
    have hpointP :
        ((Pi.single i (1 : ℝ), 0) : (Fin n → ℝ) × (Fin n → ℝ)) ∈ P := by
      exact subset_convexHull ℝ _
        (selectorBasisPoint_mem_stageSet k b a S (fun j ↦ (ha j).le) hb.le i)
    have hpointAff :
        ((Pi.single i (1 : ℝ), 0) : (Fin n → ℝ) × (Fin n → ℝ)) ∈
          affineSpan ℝ P := subset_affineSpan ℝ _ hpointP
    rw [show D = (affineSpan ℝ P).direction by rfl]
    rw [AffineSubspace.mem_direction_iff_eq_vsub_right hzeroAff]
    refine ⟨(Pi.single i (1 : ℝ), 0), hpointAff, ?_⟩
    simp [vsub_eq_sub]
  have hyBasis :
      ∀ i : Fin n, i.1 < k ∨ i ∈ S →
        ((0, Pi.single i (1 : ℝ)) : (Fin n → ℝ) × (Fin n → ℝ)) ∈ D := by
    intro i hiAllowed
    let t : ℝ := min (a i) b
    have ht_pos : 0 < t := lt_min (ha i) hb
    have hxPointP :
        ((Pi.single i (1 : ℝ), 0) : (Fin n → ℝ) × (Fin n → ℝ)) ∈ P := by
      exact subset_convexHull ℝ _
        (selectorBasisPoint_mem_stageSet k b a S (fun j ↦ (ha j).le) hb.le i)
    have hflowPointP :
        ((Pi.single i (1 : ℝ), Pi.single i t) :
            (Fin n → ℝ) × (Fin n → ℝ)) ∈ P := by
      exact subset_convexHull ℝ _
        (flowBasisPoint_mem_stageSet k b a S hb ha hSsub i hiAllowed)
    have hxPointAff :
        ((Pi.single i (1 : ℝ), 0) : (Fin n → ℝ) × (Fin n → ℝ)) ∈
          affineSpan ℝ P := subset_affineSpan ℝ _ hxPointP
    have hflowPointAff :
        ((Pi.single i (1 : ℝ), Pi.single i t) :
            (Fin n → ℝ) × (Fin n → ℝ)) ∈ affineSpan ℝ P :=
      subset_affineSpan ℝ _ hflowPointP
    have hscaledFlow :
        ((0, Pi.single i t) : (Fin n → ℝ) × (Fin n → ℝ)) ∈ D := by
      rw [show D = (affineSpan ℝ P).direction by rfl]
      rw [AffineSubspace.mem_direction_iff_eq_vsub_right hxPointAff]
      refine ⟨(Pi.single i (1 : ℝ), Pi.single i t), hflowPointAff, ?_⟩
      simp [vsub_eq_sub]
    have hnormalized := D.smul_mem t⁻¹ hscaledFlow
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hnormalize : t⁻¹ • Pi.single i t = Pi.single i (1 : ℝ) := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp [ht_ne]
      · simp [Pi.single_eq_of_ne hji]
    have hnormalizePair :
        t⁻¹ • ((0, Pi.single i t) : (Fin n → ℝ) × (Fin n → ℝ)) =
          (0, Pi.single i (1 : ℝ)) := by
      apply Prod.ext
      · simp
      · exact hnormalize
    rw [hnormalizePair] at hnormalized
    exact hnormalized
  apply le_antisymm
  · have hstageSubset :
        stageSet k b a S ⊆
          (stageCoordinateSubmodule k S :
            Set ((Fin n → ℝ) × (Fin n → ℝ))) := by
      intro p hp
      rcases (mem_stageSet_iff k b a S p).mp hp with ⟨hpMixed, hfreeze⟩
      exact (mem_stageCoordinateSubmodule_iff k S p).2 hfreeze
    have hconvSubset :
        P ⊆
          (stageCoordinateSubmodule k S :
            Set ((Fin n → ℝ) × (Fin n → ℝ))) := by
      exact convexHull_min hstageSubset (stageCoordinateSubmodule k S).convex
    have haffineLe :
        affineSpan ℝ P ≤ (stageCoordinateSubmodule k S).toAffineSubspace :=
      affineSpan_le.2 hconvSubset
    have hdirectionLe := AffineSubspace.direction_le haffineLe
    simpa [D, P] using hdirectionLe
  · intro p hp
    have hpFrozen := (mem_stageCoordinateSubmodule_iff k S p).1 hp
    have hxExpansion :
        p.1 = ∑ i : Fin n, p.1 i • Pi.single i (1 : ℝ) := by
      simpa using ((Pi.basisFun ℝ (Fin n)).sum_repr p.1).symm
    have hyExpansion :
        p.2 = ∑ i : Fin n, p.2 i • Pi.single i (1 : ℝ) := by
      simpa using ((Pi.basisFun ℝ (Fin n)).sum_repr p.2).symm
    have hxMem :
        ((p.1, 0) : (Fin n → ℝ) × (Fin n → ℝ)) ∈ D := by
      have hsum :
          ∑ i : Fin n,
              p.1 i •
                ((Pi.single i (1 : ℝ), 0) :
                  (Fin n → ℝ) × (Fin n → ℝ)) ∈ D := by
        exact Submodule.sum_mem D fun i hi ↦ D.smul_mem (p.1 i) (hxBasis i)
      have hpairExpansion :
          ((p.1, 0) : (Fin n → ℝ) × (Fin n → ℝ)) =
            ∑ i : Fin n,
              p.1 i •
                ((Pi.single i (1 : ℝ), 0) :
                  (Fin n → ℝ) × (Fin n → ℝ)) := by
        apply Prod.ext
        · calc
            p.1 = ∑ i : Fin n, p.1 i • Pi.single i (1 : ℝ) := hxExpansion
            _ = (∑ i : Fin n,
                p.1 i •
                  ((Pi.single i (1 : ℝ), 0) :
                    (Fin n → ℝ) × (Fin n → ℝ))).1 := by
              rw [Prod.fst_sum]
              simp
        · rw [Prod.snd_sum]
          simp
      rw [hpairExpansion]
      exact hsum
    have hyMem :
        ((0, p.2) : (Fin n → ℝ) × (Fin n → ℝ)) ∈ D := by
      have hsum :
          ∑ i : Fin n,
              p.2 i •
                ((0, Pi.single i (1 : ℝ)) :
                  (Fin n → ℝ) × (Fin n → ℝ)) ∈ D := by
        refine Submodule.sum_mem D ?_
        intro i hi
        by_cases hiAllowed : i.1 < k ∨ i ∈ S
        · exact D.smul_mem (p.2 i) (hyBasis i hiAllowed)
        · have hiTail : k ≤ i.1 := Nat.not_lt.mp (not_or.mp hiAllowed).1
          have hiS : i ∉ S := (not_or.mp hiAllowed).2
          have hpi : p.2 i = 0 := hpFrozen i hiTail hiS
          simp [hpi]
      have hpairExpansion :
          ((0, p.2) : (Fin n → ℝ) × (Fin n → ℝ)) =
            ∑ i : Fin n,
              p.2 i •
                ((0, Pi.single i (1 : ℝ)) :
                  (Fin n → ℝ) × (Fin n → ℝ)) := by
        apply Prod.ext
        · rw [Prod.fst_sum]
          simp
        · calc
            p.2 = ∑ i : Fin n, p.2 i • Pi.single i (1 : ℝ) := hyExpansion
            _ = (∑ i : Fin n,
                p.2 i •
                  ((0, Pi.single i (1 : ℝ)) :
                    (Fin n → ℝ) × (Fin n → ℝ))).2 := by
              rw [Prod.snd_sum]
              simp
      rw [hpairExpansion]
      exact hsum
    -- The two coordinate-block expansions reconstruct the arbitrary vector in the staged
    -- coordinate subspace.
    have hdecomp :
        p = ((p.1, 0) : (Fin n → ℝ) × (Fin n → ℝ)) + (0, p.2) := by
      ext <;> simp
    rw [hdecomp]
    simpa only [D, P] using D.add_mem hxMem hyMem

/-- With positive budget and capacities, releasing one more tail-flow coordinate increases
the affine dimension of the staged hull by exactly one. -/
theorem stageSet_finrank_insert_released
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n))
    (hb : 0 < b)
    (ha : ∀ j, 0 < a j)
    (hSsub : ∀ ⦃j : Fin n⦄, j ∈ S → k ≤ j.1)
    {i : Fin n}
    (hiS : i ∉ S)
    (hiTail : k ≤ i.1) :
    Module.finrank ℝ
        (affineSpan ℝ (convexHull ℝ (stageSet k b a (insert i S)))).direction =
      Module.finrank ℝ
          (affineSpan ℝ (convexHull ℝ (stageSet k b a S))).direction + 1 := by
  classical
  let eY : (Fin n → ℝ) × (Fin n → ℝ) := (0, Pi.single i (1 : ℝ))
  let Kold := stageCoordinateSubmodule (n := n) k S
  let Knew := stageCoordinateSubmodule (n := n) k (insert i S)
  have hKoldLe : Kold ≤ Knew := by
    intro p hp
    rw [mem_stageCoordinateSubmodule_iff] at hp ⊢
    intro j hjTail hjNotInsert
    exact hp j hjTail (fun hjS ↦ hjNotInsert (Finset.mem_insert_of_mem hjS))
  have heYNew : eY ∈ Knew := by
    rw [mem_stageCoordinateSubmodule_iff]
    intro j hjTail hjNotInsert
    have hji : j ≠ i := by
      intro hEq
      subst hEq
      exact hjNotInsert (by simp)
    simp [eY, Pi.single_eq_of_ne hji]
  have heYNotOld : eY ∉ Kold := by
    intro heY
    have hzero :=
      (mem_stageCoordinateSubmodule_iff k S eY).1 heY i hiTail hiS
    simpa [eY] using hzero
  have hKnewEq : Knew = Kold ⊔ Submodule.span ℝ {eY} := by
    apply le_antisymm
    · intro p hp
      let p0 : (Fin n → ℝ) × (Fin n → ℝ) := p - p.2 i • eY
      have hpNew := (mem_stageCoordinateSubmodule_iff k (insert i S) p).1 hp
      have hp0Old : p0 ∈ Kold := by
        rw [mem_stageCoordinateSubmodule_iff]
        intro j hjTail hjNotS
        by_cases hji : j = i
        · subst hji
          simp [p0, eY]
        · have hjNotInsert : j ∉ insert i S := by simp [hji, hjNotS]
          have hpj : p.2 j = 0 := hpNew j hjTail hjNotInsert
          simp [p0, eY, hpj, Pi.single_eq_of_ne hji]
      have hline : p.2 i • eY ∈ Submodule.span ℝ {eY} := by
        exact (Submodule.span ℝ {eY}).smul_mem (p.2 i) (Submodule.subset_span (by simp))
      have hp0Sup : p0 ∈ Kold ⊔ Submodule.span ℝ {eY} :=
        (show Kold ≤ Kold ⊔ Submodule.span ℝ {eY} from le_sup_left) hp0Old
      have hlineSup : p.2 i • eY ∈ Kold ⊔ Submodule.span ℝ {eY} :=
        (show Submodule.span ℝ {eY} ≤ Kold ⊔ Submodule.span ℝ {eY} from le_sup_right) hline
      have hpDecomp : p = p0 + p.2 i • eY := by
        apply Prod.ext
        · simp [p0, eY]
        · funext j
          by_cases hji : j = i
          · subst hji
            simp [p0, eY]
          · simp [p0, eY, Pi.single_eq_of_ne hji]
      rw [hpDecomp]
      exact (Kold ⊔ Submodule.span ℝ {eY}).add_mem hp0Sup hlineSup
    · refine sup_le hKoldLe ?_
      exact Submodule.span_le.2 (Set.singleton_subset_iff.2 heYNew)
  have hInsertSub :
      ∀ ⦃j : Fin n⦄, j ∈ insert i S → k ≤ j.1 := by
    intro j hj
    rcases Finset.mem_insert.mp hj with hji | hjS
    · simpa [hji] using hiTail
    · exact hSsub hjS
  rw [stageSet_affineSpan_direction k b a (insert i S) hb ha hInsertSub,
    stageSet_affineSpan_direction k b a S hb ha hSsub]
  change Module.finrank ℝ Knew = Module.finrank ℝ Kold + 1
  rw [hKnewEq]
  exact Submodule.finrank_sup_span_singleton heYNotOld

/-- Slicing an old staged face by `x_i = 0` lowers its affine
dimension by at most one when `i` has not yet been released. -/
theorem stageFace_finrank_le_zeroSelectorSlice_add_one
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C S L : Finset (Fin n)) (lam : ℝ)
    (hCsub : ∀ ⦃j : Fin n⦄, j ∈ C → j.1 < k)
    (hLsub : L ⊆ S)
    {i : Fin n}
    (hiS : i ∉ S)
    (hiTail : k ≤ i.1)
    {p0 : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp0 : p0 ∈ stageFace k b a C S L lam) :
    Module.finrank ℝ (affineSpan ℝ (stageFace k b a C S L lam)).direction ≤
      Module.finrank ℝ
          (affineSpan ℝ
            (stageFace k b a C S L lam ∩ {q | q.1 i = 0})).direction + 1 := by
  let F : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    stageFace k b a C S L lam
  let Z : Set ((Fin n → ℝ) × (Fin n → ℝ)) := F ∩ {q | q.1 i = 0}
  let R := zeroSelector (n := n) i
  let D := (affineSpan ℝ F).direction
  let DZ := (affineSpan ℝ Z).direction
  let RD := R.domRestrict D
  have hproject : ∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄, p ∈ F → R p ∈ Z := by
    intro p hp
    simpa [F, Z, R] using
      zeroSelector_mem_stageFace_slice
        k b a C S L lam hCsub hLsub hiS hiTail hp
  have himageSubset : R '' F ⊆ Z := by
    rintro q ⟨p, hp, rfl⟩
    exact hproject hp
  have hmapAffineLe :
      (affineSpan ℝ F).map R.toAffineMap ≤ affineSpan ℝ Z := by
    rw [AffineSubspace.map_span]
    exact affineSpan_mono ℝ himageSubset
  have hp0F : p0 ∈ F := by
    simpa [F] using hp0
  have hp0Aff : p0 ∈ affineSpan ℝ F :=
    subset_affineSpan ℝ F hp0F
  have hRp0Z : R p0 ∈ Z := hproject hp0
  have hRp0Aff : R p0 ∈ affineSpan ℝ Z := subset_affineSpan ℝ Z hRp0Z
  have hRDirection : ∀ v ∈ D, R v ∈ DZ := by
    intro v hv
    have hDDef : D = (affineSpan ℝ F).direction := rfl
    rw [hDDef] at hv
    rw [AffineSubspace.mem_direction_iff_eq_vsub_right hp0Aff] at hv
    rcases hv with ⟨q, hqAff, rfl⟩
    have hRqMap : R q ∈ (affineSpan ℝ F).map R.toAffineMap := by
      exact ⟨q, hqAff, rfl⟩
    have hRqAff : R q ∈ affineSpan ℝ Z := hmapAffineLe hRqMap
    have hdiff : R q - R p0 ∈ (affineSpan ℝ Z).direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hRqAff hRp0Aff
    simpa [R, DZ] using hdiff
  have hRangeLe : LinearMap.range RD ≤ DZ := by
    rintro v ⟨w, rfl⟩
    exact hRDirection w w.property
  have hRangeRank : Module.finrank ℝ (LinearMap.range RD) ≤ Module.finrank ℝ DZ :=
    Submodule.finrank_mono hRangeLe
  let X := selectorCoordinate (n := n) i
  let Kcoord : LinearMap.ker RD →ₗ[ℝ] ℝ :=
    X.comp (D.subtype.comp (LinearMap.ker RD).subtype)
  have hKcoordInjective : Function.Injective Kcoord := by
    intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    have huR : R (u : (Fin n → ℝ) × (Fin n → ℝ)) = 0 := by
      have huKernel := LinearMap.mem_ker.mp u.property
      exact huKernel
    have hvR : R (v : (Fin n → ℝ) × (Fin n → ℝ)) = 0 := by
      have hvKernel := LinearMap.mem_ker.mp v.property
      exact hvKernel
    apply Prod.ext
    · funext j
      by_cases hji : j = i
      · subst hji
        simpa [Kcoord, X, selectorCoordinate] using huv
      · have huCoord := congrArg (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ q.1 j) huR
        have hvCoord := congrArg (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ q.1 j) hvR
        change (zeroSelector i (u :
          (Fin n → ℝ) × (Fin n → ℝ))).1 j = 0 at huCoord
        change (zeroSelector i (v :
          (Fin n → ℝ) × (Fin n → ℝ))).1 j = 0 at hvCoord
        rw [zeroSelector_fst_apply] at huCoord hvCoord
        simp [hji] at huCoord hvCoord
        rw [huCoord, hvCoord]
    · have huFlow := congrArg (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ q.2) huR
      have hvFlow := congrArg (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ q.2) hvR
      change (zeroSelector i (u :
        (Fin n → ℝ) × (Fin n → ℝ))).2 = 0 at huFlow
      change (zeroSelector i (v :
        (Fin n → ℝ) × (Fin n → ℝ))).2 = 0 at hvFlow
      rw [zeroSelector_snd_apply] at huFlow hvFlow
      rw [huFlow, hvFlow]
  have hKernelRank : Module.finrank ℝ (LinearMap.ker RD) ≤ 1 := by
    simpa using Kcoord.finrank_le_finrank_of_injective hKcoordInjective
  have hRankNullity := RD.finrank_range_add_finrank_ker
  -- Rank-nullity bounds the lost selector direction by the one-dimensional kernel.
  change Module.finrank ℝ D ≤ Module.finrank ℝ DZ + 1
  omega

/-- For positive budget, nonnegative capacities and nonnegative excess, a nonempty stage
equality face has strictly smaller affine dimension than the staged hull. -/
theorem stageFace_finrank_lt_ambient
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C S L : Finset (Fin n)) (lam : ℝ)
    (hb : 0 < b)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hlam_nonneg : 0 ≤ lam)
    {p0 : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp0 : p0 ∈ stageFace k b a C S L lam) :
    Module.finrank ℝ (affineSpan ℝ (stageFace k b a C S L lam)).direction <
      Module.finrank ℝ
        (affineSpan ℝ (convexHull ℝ (stageSet k b a S))).direction := by
  let P : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    convexHull ℝ (stageSet k b a S)
  let F : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    stageFace k b a C S L lam
  let A := stageLinearMap a C S L lam
  let c : ℝ := ∑ j ∈ C, max (a j - lam) 0
  let pLoose : (Fin n → ℝ) × (Fin n → ℝ) :=
    ((fun _ ↦ (1 : ℝ)), fun _ ↦ (0 : ℝ))
  have hfaceSubset : F ⊆ P := by
    intro q hq
    exact (mem_stageFace_iff k b a C S L lam q).mp hq |>.1
  have hpLooseP : pLoose ∈ P := by
    exact subset_convexHull ℝ _
      (allSelectorsOne_zeroFlow_mem_stageSet k b a S hb.le ha_nonneg)
  have hpLooseValue : stageValue a C S L lam pLoose < b := by
    have hLamSumNonneg : 0 ≤ ∑ j ∈ L, lam := by
      exact Finset.sum_nonneg fun j hj ↦ hlam_nonneg
    have hvalueEq :
        stageValue a C S L lam pLoose = -(∑ j ∈ L, lam) := by
      simp [stageValue, pLoose]
    rw [hvalueEq]
    linarith
  have hfaceAffineLevel :
      ∀ q ∈ affineSpan ℝ F, A q = b - c := by
    intro q hq
    refine affineSpan_induction (k := ℝ) (s := F) (p := fun z ↦ A z = b - c) hq ?_ ?_
    · intro z hz
      have hzEq := (mem_stageFace_iff k b a C S L lam z).mp hz |>.2
      have hsplit := stageValue_eq_linear_add_constant a C S L lam z
      dsimp [A, c]
      linarith
    · intro t x y z hx hy hz
      simp only [vsub_eq_sub, vadd_eq_add, map_add, map_sub, map_smul]
      rw [hx, hy, hz]
      ring
  have hpLooseNotAff : pLoose ∉ affineSpan ℝ F := by
    intro hpLooseAff
    have hlevel := hfaceAffineLevel pLoose hpLooseAff
    have hsplit := stageValue_eq_linear_add_constant a C S L lam pLoose
    dsimp [A, c] at hlevel
    linarith
  have hAffineLe : affineSpan ℝ F ≤ affineSpan ℝ P := affineSpan_mono ℝ hfaceSubset
  have hAffineNotGe : ¬ affineSpan ℝ P ≤ affineSpan ℝ F := by
    intro hge
    exact hpLooseNotAff (hge (subset_affineSpan ℝ P hpLooseP))
  have hAffineNe : affineSpan ℝ F ≠ affineSpan ℝ P := by
    intro hEq
    apply hAffineNotGe
    rw [hEq]
  have hAffineLt : affineSpan ℝ F < affineSpan ℝ P :=
    lt_of_le_of_ne hAffineLe hAffineNe
  have hAffineNonempty :
      (affineSpan ℝ F : Set ((Fin n → ℝ) × (Fin n → ℝ))).Nonempty := by
    exact ⟨p0, subset_affineSpan ℝ F hp0⟩
  have hDirectionLt :
      (affineSpan ℝ F).direction < (affineSpan ℝ P).direction :=
    AffineSubspace.direction_lt_of_nonempty hAffineLt hAffineNonempty
  -- Strict inclusion of finite-dimensional direction spaces is strict inequality of finranks.
  simpa [F, P] using Submodule.finrank_lt_finrank_of_lt hDirectionLt

/-- Every staged equality face is exposed once the staged inequality is
known to be valid and sharp at one point. -/
theorem stageFace_isExposed_of_valid
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C S L : Finset (Fin n)) (lam : ℝ)
    (hvalid :
      ∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
        p ∈ convexHull ℝ (stageSet k b a S) →
          stageValue a C S L lam p ≤ b)
    {p0 : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp0 : p0 ∈ stageFace k b a C S L lam) :
    IsExposed ℝ
      (convexHull ℝ (stageSet k b a S))
      (stageFace k b a C S L lam) := by
  let Lmap := stageLinearMap a C S L lam
  let δ : ℝ := b - ∑ j ∈ C, max (a j - lam) 0
  have hvalue_split :
      ∀ q : (Fin n → ℝ) × (Fin n → ℝ),
        stageValue a C S L lam q =
          Lmap q + ∑ j ∈ C, max (a j - lam) 0 := by
    intro q
    -- The staged owner is already normalized to this affine form.
    simpa [Lmap] using stageValue_eq_linear_add_constant a C S L lam q
  rcases (mem_stageFace_iff k b a C S L lam p0).mp hp0 with ⟨hp0P, hp0EqFace⟩
  have hvalid_linear :
      ∀ q ∈ convexHull ℝ (stageSet k b a S), Lmap q ≤ δ := by
    intro q hq
    have hqValid := hvalid hq
    have hsplit := hvalue_split q
    dsimp [δ] at *
    linarith
  have hp0_eq : Lmap p0 = δ := by
    -- The chosen face point attains the exposing level.
    have hsplit := hvalue_split p0
    dsimp [δ] at *
    linarith
  have hface_eq :
      stageFace k b a C S L lam =
        {q | q ∈ convexHull ℝ (stageSet k b a S) ∧ Lmap q = δ} := by
    ext q
    constructor
    · intro hq
      rcases (mem_stageFace_iff k b a C S L lam q).mp hq with ⟨hqP, hqEq⟩
      refine ⟨hqP, ?_⟩
      have hsplit := hvalue_split q
      dsimp [δ] at *
      linarith
    · intro hq
      rcases hq with ⟨hqP, hqEq⟩
      refine (mem_stageFace_iff k b a C S L lam q).mpr ⟨hqP, ?_⟩
      have hsplit := hvalue_split q
      dsimp [δ] at *
      linarith
  have hface_toExposed :
      stageFace k b a C S L lam =
        (⟨Lmap, Lmap.continuous_of_finiteDimensional⟩ :
          ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ).toExposed
            (convexHull ℝ (stageSet k b a S)) := by
    rw [hface_eq]
    exact LinearMap.eq_set_eq_toExposed_of_mem (fun ⦃p⦄ hp ↦ hvalid_linear p hp) hp0P hp0_eq
  -- Rewriting the staged equality set as a `toExposed` set yields exposedness directly.
  rw [hface_toExposed]
  exact ContinuousLinearMap.toExposed.isExposed

/-- For positive budget and capacities and a head cover with a capacity exceeding its
positive excess, releasing an additional tail without lifting preserves staged validity
and facetness. -/
theorem stageFacet_insert_released
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C S : Finset (Fin n)) (lam : ℝ)
    (hb : 0 < b)
    (ha : ∀ j, 0 < a j)
    (hCsub : ∀ ⦃j : Fin n⦄, j ∈ C → j.1 < k)
    (hSsub : ∀ ⦃j : Fin n⦄, j ∈ S → k ≤ j.1)
    (hcover : C.sum a = b + lam)
    (hlam_pos : 0 < lam)
    {j0 i : Fin n}
    (hj0C : j0 ∈ C)
    (hj0lt : lam < a j0)
    (hiS : i ∉ S)
    (hiTail : k ≤ i.1)
    (hOldFacet :
      IsFacetOf
        (convexHull ℝ (stageSet k b a S))
        (stageFace k b a C S ∅ lam)) :
    (∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
        p ∈ convexHull ℝ (stageSet k b a (insert i S)) →
          stageValue a C (insert i S) ∅ lam p ≤ b) ∧
      IsFacetOf
        (convexHull ℝ (stageSet k b a (insert i S)))
        (stageFace k b a C (insert i S) ∅ lam) := by
  let Pold : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    convexHull ℝ (stageSet k b a S)
  let Pnew : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    convexHull ℝ (stageSet k b a (insert i S))
  let Fold : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    stageFace k b a C S ∅ lam
  let Fnew : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    stageFace k b a C (insert i S) ∅ lam
  have hInsertSub : ∀ ⦃j : Fin n⦄, j ∈ insert i S → k ≤ j.1 := by
    intro j hj
    rcases Finset.mem_insert.mp hj with hji | hjS
    · simpa [hji] using hiTail
    · exact hSsub hjS
  have hvalidNew :
      ∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
        p ∈ Pnew → stageValue a C (insert i S) ∅ lam p ≤ b := by
    intro p hp
    exact stageValue_le_of_mem_convexHull
      k b a C (insert i S) ∅ lam (fun j ↦ (ha j).le) hCsub hInsertSub (by simp)
      hcover hlam_pos hp
  rcases hOldFacet.1 with ⟨p0, hp0⟩
  rcases coupledPoint_mem_stageFace_insert_released
      k b a C S lam ha hCsub hSsub hcover hlam_pos hj0C hj0lt hiS hiTail with
    ⟨hq, hqiPos⟩
  let q : (Fin n → ℝ) × (Fin n → ℝ) :=
    ((fun j ↦ if j = i then 1 else if j ∈ C then 1 else 0),
      fun j ↦
        if j = j0 then a j0 - lam + min (a i) lam
        else if j = i then min (a i) lam
        else if j ∈ C.erase j0 then a j else 0)
  have hqFnew : q ∈ Fnew := by
    simpa [q, Fnew] using hq
  have hqiPos' : 0 < q.2 i := by
    simpa [q] using hqiPos
  have hFoldSubset : Fold ⊆ Fnew := by
    intro p hp
    have hslice := stageFace_eq_insert_released_inter_zero k b a C S lam hiS hiTail
    have hp' : p ∈ stageFace k b a C S ∅ lam := by simpa [Fold] using hp
    rw [hslice] at hp'
    simpa [Fnew] using hp'.1
  have hp0Fnew : p0 ∈ Fnew := hFoldSubset hp0
  have hp0Zero : p0.2 i = 0 := by
    have hp0Ambient := (mem_stageFace_iff k b a C S ∅ lam p0).mp hp0 |>.1
    have hslice := stageHull_eq_insert_released_inter_zero k b a S hiS hiTail
    rw [hslice] at hp0Ambient
    exact hp0Ambient.2
  have hFaceDirectionLe :
      (affineSpan ℝ Fold).direction ≤ (affineSpan ℝ Fnew).direction :=
    AffineSubspace.direction_le (affineSpan_mono ℝ hFoldSubset)
  have hqSubP0New : q - p0 ∈ (affineSpan ℝ Fnew).direction := by
    have hp0Aff : p0 ∈ affineSpan ℝ Fnew := subset_affineSpan ℝ _ hp0Fnew
    rw [AffineSubspace.mem_direction_iff_eq_vsub_right hp0Aff]
    refine ⟨q, subset_affineSpan ℝ _ hqFnew, ?_⟩
    simp [vsub_eq_sub]
  have hqSubP0NotOld : q - p0 ∉ (affineSpan ℝ Fold).direction := by
    intro hOldDirection
    have hFoldAmbient : Fold ⊆ Pold := by
      intro p hp
      exact (mem_stageFace_iff k b a C S ∅ lam p).mp hp |>.1
    have hInOldAmbient :
        q - p0 ∈ (affineSpan ℝ Pold).direction :=
      AffineSubspace.direction_le (affineSpan_mono ℝ hFoldAmbient) hOldDirection
    have hFrozen : (q - p0).2 i = 0 := by
      rw [show (affineSpan ℝ Pold).direction =
          stageCoordinateSubmodule k S by
        simpa [Pold] using stageSet_affineSpan_direction k b a S hb ha hSsub]
        at hInOldAmbient
      exact (mem_stageCoordinateSubmodule_iff k S (q - p0)).1
        hInOldAmbient i hiTail hiS
    have hcoord : (q - p0).2 i = q.2 i := by simp [hp0Zero]
    linarith
  have hFaceDirectionLt :
      (affineSpan ℝ Fold).direction < (affineSpan ℝ Fnew).direction := by
    exact lt_of_le_of_ne hFaceDirectionLe (fun hEq ↦ hqSubP0NotOld (hEq.symm ▸ hqSubP0New))
  have hFaceFinrankLt :
      Module.finrank ℝ (affineSpan ℝ Fold).direction <
        Module.finrank ℝ (affineSpan ℝ Fnew).direction :=
    Submodule.finrank_lt_finrank_of_lt hFaceDirectionLt
  have hAmbientFinrank :
      Module.finrank ℝ (affineSpan ℝ Pnew).direction =
        Module.finrank ℝ (affineSpan ℝ Pold).direction + 1 := by
    simpa [Pnew, Pold] using
      stageSet_finrank_insert_released k b a S hb ha hSsub hiS hiTail
  have hNewProper :
      Module.finrank ℝ (affineSpan ℝ Fnew).direction <
        Module.finrank ℝ (affineSpan ℝ Pnew).direction := by
    simpa [Fnew, Pnew] using
      stageFace_finrank_lt_ambient
        k b a C (insert i S) ∅ lam hb (fun j ↦ (ha j).le) hlam_pos.le hqFnew
  have hOldCodim :
      Module.finrank ℝ (affineSpan ℝ Fold).direction + 1 =
        Module.finrank ℝ (affineSpan ℝ Pold).direction := by
    simpa [Fold, Pold] using hOldFacet.2.2
  have hNewCodim :
      Module.finrank ℝ (affineSpan ℝ Fnew).direction + 1 =
        Module.finrank ℝ (affineSpan ℝ Pnew).direction := by
    omega
  refine ⟨hvalidNew, ?_⟩
  rw [isFacetOf_iff]
  refine ⟨⟨q, hqFnew⟩, ?_, hNewCodim⟩
  -- Validity and the explicit tight point expose the new staged equality face.
  simpa [Pnew, Fnew] using
    stageFace_isExposed_of_valid k b a C (insert i S) ∅ lam hvalidNew hqFnew

/-- For positive budget and capacities, releasing and lifting an additional tail whose
capacity strictly exceeds the positive cover excess preserves staged validity and
facetness, provided the existing lifted tails are already released. -/
theorem stageFacet_insert_released_lifted
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C S L : Finset (Fin n)) (lam : ℝ)
    (hb : 0 < b)
    (ha : ∀ j, 0 < a j)
    (hCsub : ∀ ⦃j : Fin n⦄, j ∈ C → j.1 < k)
    (hSsub : ∀ ⦃j : Fin n⦄, j ∈ S → k ≤ j.1)
    (hLsub : L ⊆ S)
    (hcover : C.sum a = b + lam)
    (hlam_pos : 0 < lam)
    {i : Fin n}
    (hiS : i ∉ S)
    (hiTail : k ≤ i.1)
    (hlam_lt_ai : lam < a i)
    (hOldFacet :
      IsFacetOf
        (convexHull ℝ (stageSet k b a S))
        (stageFace k b a C S L lam)) :
    (∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
        p ∈ convexHull ℝ (stageSet k b a (insert i S)) →
          stageValue a C (insert i S) (insert i L) lam p ≤ b) ∧
      IsFacetOf
        (convexHull ℝ (stageSet k b a (insert i S)))
        (stageFace k b a C (insert i S) (insert i L) lam) := by
  classical
  let Pold : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    convexHull ℝ (stageSet k b a S)
  let Pnew : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    convexHull ℝ (stageSet k b a (insert i S))
  let Fold : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    stageFace k b a C S L lam
  let Fnew : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    stageFace k b a C (insert i S) (insert i L) lam
  let Z : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    Fold ∩ {q | q.1 i = 0}
  let pLam : (Fin n → ℝ) × (Fin n → ℝ) :=
    ((fun j ↦ if j = i then 1 else if j ∈ C then 1 else 0),
      fun j ↦ if j = i then lam else if j ∈ C then a j else 0)
  let pAi : (Fin n → ℝ) × (Fin n → ℝ) :=
    ((fun j ↦ if j = i then 1 else if j ∈ C then 1 else 0),
      fun j ↦ if j = i then a i else if j ∈ C then a j else 0)
  have hInsertSub : ∀ ⦃j : Fin n⦄, j ∈ insert i S → k ≤ j.1 := by
    intro j hj
    rcases Finset.mem_insert.mp hj with hji | hjS
    · simpa [hji] using hiTail
    · exact hSsub hjS
  have hInsertLSub : insert i L ⊆ insert i S := by
    intro j hj
    rcases Finset.mem_insert.mp hj with hji | hjL
    · exact Finset.mem_insert.mpr (Or.inl hji)
    · exact Finset.mem_insert_of_mem (hLsub hjL)
  have hvalidNew :
      ∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
        p ∈ Pnew → stageValue a C (insert i S) (insert i L) lam p ≤ b := by
    intro p hp
    exact stageValue_le_of_mem_convexHull
      k b a C (insert i S) (insert i L) lam (fun j ↦ (ha j).le) hCsub hInsertSub
      hInsertLSub hcover hlam_pos hp
  have hpLamNew : pLam ∈ Fnew := by
    -- The first new tight point has profile `(x_i,y_i) = (1,lam)`.
    simpa [pLam, Fnew] using
      liftedPoint_mem_stageFace
        k b a C S L lam lam (fun j ↦ (ha j).le) hCsub hSsub hLsub hcover
        hlam_pos.le hiS hiTail le_rfl hlam_lt_ai.le
  have hpAiNew : pAi ∈ Fnew := by
    -- The second new tight point has profile `(x_i,y_i) = (1,a_i)`.
    simpa [pAi, Fnew] using
      liftedPoint_mem_stageFace
        k b a C S L lam (a i) (fun j ↦ (ha j).le) hCsub hSsub hLsub hcover
        hlam_pos.le hiS hiTail hlam_lt_ai.le le_rfl
  rcases hOldFacet.1 with ⟨p0, hp0⟩
  let z0 := zeroSelector i p0
  have hz0Z : z0 ∈ Z := by
    simpa [z0, Z, Fold] using
      zeroSelector_mem_stageFace_slice
        k b a C S L lam hCsub hLsub hiS hiTail hp0
  have hZSubsetNew : Z ⊆ Fnew := by
    intro q hq
    have hqOld : q ∈ stageFace k b a C S L lam := by
      simpa [Z, Fold] using hq.1
    have hqXi : q.1 i = 0 := by
      simpa [Z] using hq.2
    have hqOldData :=
      (mem_stageFace_iff k b a C S L lam q).mp hqOld
    have hqNewAmbient : q ∈ Pnew := by
      have hslice := stageHull_eq_insert_released_inter_zero k b a S hiS hiTail
      rw [hslice] at hqOldData
      simpa [Pnew] using hqOldData.1.1
    have hqNewValue :
        stageValue a C (insert i S) (insert i L) lam q = b := by
      calc
        stageValue a C (insert i S) (insert i L) lam q =
            stageValue a C S L lam q - lam * q.1 i :=
          stageValue_insert_released_lifted a C S L lam q hiS hLsub
        _ = b := by rw [hqOldData.2, hqXi, mul_zero, sub_zero]
    simpa [Fnew] using
      (mem_stageFace_iff k b a C (insert i S) (insert i L) lam q).mpr
        ⟨hqNewAmbient, hqNewValue⟩
  let X := selectorCoordinate (n := n) i
  have hAffineZSelectorZero :
      affineSpan ℝ Z ≤ (LinearMap.ker X).toAffineSubspace := by
    rw [affineSpan_le]
    intro q hq
    change q.1 i = 0
    exact hq.2
  have hpLamNotAffineZ : pLam ∉ affineSpan ℝ Z := by
    intro hpLam
    have hzero := hAffineZSelectorZero hpLam
    change X pLam = 0 at hzero
    simpa [X, pLam, selectorCoordinate] using hzero
  let G : Set ((Fin n → ℝ) × (Fin n → ℝ)) := insert pLam Z
  let profileMap :=
    flowCoordinate (n := n) i -
      lam • selectorCoordinate (n := n) i
  have hZProfile : ∀ ⦃q : (Fin n → ℝ) × (Fin n → ℝ)⦄, q ∈ Z → profileMap q = 0 := by
    intro q hq
    have hqOld : q ∈ stageFace k b a C S L lam := by
      simpa [Z, Fold] using hq.1
    have hqXi : q.1 i = 0 := by
      simpa [Z] using hq.2
    have hqOldAmbient :=
      (mem_stageFace_iff k b a C S L lam q).mp hqOld |>.1
    have hslice := stageHull_eq_insert_released_inter_zero k b a S hiS hiTail
    rw [hslice] at hqOldAmbient
    have hqYi : q.2 i = 0 := by simpa using hqOldAmbient.2
    simp [profileMap, flowCoordinate,
      selectorCoordinate, hqXi, hqYi]
  have hAffineGProfileZero :
      affineSpan ℝ G ≤ (LinearMap.ker profileMap).toAffineSubspace := by
    rw [affineSpan_le]
    intro q hq
    change profileMap q = 0
    rcases hq with hqpLam | hqZ
    · subst q
      simp [profileMap, flowCoordinate,
        selectorCoordinate, pLam]
    · exact hZProfile hqZ
  have hpAiNotAffineG : pAi ∉ affineSpan ℝ G := by
    intro hpAi
    have hzero := hAffineGProfileZero hpAi
    change profileMap pAi = 0 at hzero
    simp [profileMap, flowCoordinate,
      selectorCoordinate, pAi] at hzero
    linarith
  have hAffineZLtG : affineSpan ℝ Z < affineSpan ℝ G := by
    have hle : affineSpan ℝ Z ≤ affineSpan ℝ G := by
      exact affineSpan_mono ℝ (Set.subset_insert pLam Z)
    refine lt_of_le_of_ne hle ?_
    intro hEq
    apply hpLamNotAffineZ
    rw [hEq]
    exact subset_affineSpan ℝ G (Set.mem_insert pLam Z)
  have hAffineGLeNew : affineSpan ℝ G ≤ affineSpan ℝ Fnew := by
    apply affineSpan_mono ℝ
    intro q hq
    rcases hq with hqpLam | hqZ
    · simpa [hqpLam] using hpLamNew
    · exact hZSubsetNew hqZ
  have hAffineGLtNew : affineSpan ℝ G < affineSpan ℝ Fnew := by
    refine lt_of_le_of_ne hAffineGLeNew ?_
    intro hEq
    apply hpAiNotAffineG
    rw [hEq]
    exact subset_affineSpan ℝ Fnew hpAiNew
  have hZNonempty : (affineSpan ℝ Z : Set ((Fin n → ℝ) × (Fin n → ℝ))).Nonempty :=
    ⟨z0, subset_affineSpan ℝ Z hz0Z⟩
  have hGNonempty : (affineSpan ℝ G : Set ((Fin n → ℝ) × (Fin n → ℝ))).Nonempty :=
    ⟨pLam, subset_affineSpan ℝ G (Set.mem_insert pLam Z)⟩
  have hDirectionZLtG :
      (affineSpan ℝ Z).direction < (affineSpan ℝ G).direction :=
    AffineSubspace.direction_lt_of_nonempty hAffineZLtG hZNonempty
  have hDirectionGLtNew :
      (affineSpan ℝ G).direction < (affineSpan ℝ Fnew).direction :=
    AffineSubspace.direction_lt_of_nonempty hAffineGLtNew hGNonempty
  have hFinrankZLtG :
      Module.finrank ℝ (affineSpan ℝ Z).direction <
        Module.finrank ℝ (affineSpan ℝ G).direction :=
    Submodule.finrank_lt_finrank_of_lt hDirectionZLtG
  have hFinrankGLtNew :
      Module.finrank ℝ (affineSpan ℝ G).direction <
        Module.finrank ℝ (affineSpan ℝ Fnew).direction :=
    Submodule.finrank_lt_finrank_of_lt hDirectionGLtNew
  have hOldLeZAddOne :
      Module.finrank ℝ (affineSpan ℝ Fold).direction ≤
        Module.finrank ℝ (affineSpan ℝ Z).direction + 1 := by
    simpa [Fold, Z] using
      stageFace_finrank_le_zeroSelectorSlice_add_one
        k b a C S L lam hCsub hLsub hiS hiTail hp0
  have hAmbientFinrank :
      Module.finrank ℝ (affineSpan ℝ Pnew).direction =
        Module.finrank ℝ (affineSpan ℝ Pold).direction + 1 := by
    simpa [Pnew, Pold] using
      stageSet_finrank_insert_released k b a S hb ha hSsub hiS hiTail
  have hOldCodim :
      Module.finrank ℝ (affineSpan ℝ Fold).direction + 1 =
        Module.finrank ℝ (affineSpan ℝ Pold).direction := by
    simpa [Fold, Pold] using hOldFacet.2.2
  have hNewProper :
      Module.finrank ℝ (affineSpan ℝ Fnew).direction <
        Module.finrank ℝ (affineSpan ℝ Pnew).direction := by
    simpa [Fnew, Pnew] using
      stageFace_finrank_lt_ambient
        k b a C (insert i S) (insert i L) lam hb (fun j ↦ (ha j).le) hlam_pos.le hpAiNew
  have hNewCodim :
      Module.finrank ℝ (affineSpan ℝ Fnew).direction + 1 =
        Module.finrank ℝ (affineSpan ℝ Pnew).direction := by
    omega
  refine ⟨hvalidNew, ?_⟩
  rw [isFacetOf_iff]
  refine ⟨⟨pAi, hpAiNew⟩, ?_, hNewCodim⟩
  -- Validity exposes the lifted face, and the two strict affine-span extensions force the
  -- required codimension-one equality.
  simpa [Pnew, Fnew] using
    stageFace_isExposed_of_valid
      k b a C (insert i S) (insert i L) lam hvalidNew hpAiNew

/-- For positive budget, capacities and cover excess, a zero-tail stage facet for a head cover
with a capacity above the excess transfers to any finite set of unlifted tail releases. -/
theorem stageFacet_release_finset
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C S : Finset (Fin n)) (lam : ℝ)
    (hb : 0 < b)
    (ha : ∀ j, 0 < a j)
    (hCsub : ∀ ⦃j : Fin n⦄, j ∈ C → j.1 < k)
    (hSsub : ∀ ⦃j : Fin n⦄, j ∈ S → k ≤ j.1)
    (hcover : C.sum a = b + lam)
    (hlam_pos : 0 < lam)
    {j0 : Fin n}
    (hj0C : j0 ∈ C)
    (hj0lt : lam < a j0)
    (hBase :
      (∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
          p ∈ convexHull ℝ (stageSet k b a ∅) →
            stageValue a C ∅ ∅ lam p ≤ b) ∧
        IsFacetOf
          (convexHull ℝ (stageSet k b a ∅))
          (stageFace k b a C ∅ ∅ lam)) :
    (∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
        p ∈ convexHull ℝ (stageSet k b a S) →
          stageValue a C S ∅ lam p ≤ b) ∧
      IsFacetOf
        (convexHull ℝ (stageSet k b a S))
        (stageFace k b a C S ∅ lam) := by
  -- Induct on the released set, using the one-coordinate rank jump at each insertion.
  have hAll :
      ∀ T : Finset (Fin n),
        (∀ ⦃j : Fin n⦄, j ∈ T → k ≤ j.1) →
          (∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
              p ∈ convexHull ℝ (stageSet k b a T) →
                stageValue a C T ∅ lam p ≤ b) ∧
            IsFacetOf
              (convexHull ℝ (stageSet k b a T))
              (stageFace k b a C T ∅ lam) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro _
        simpa using hBase
    | @insert i T hiT ih =>
        intro hInsertSub
        have hTsub : ∀ ⦃j : Fin n⦄, j ∈ T → k ≤ j.1 := by
          intro j hj
          exact hInsertSub (Finset.mem_insert_of_mem hj)
        have hiTail : k ≤ i.1 := hInsertSub (Finset.mem_insert_self i T)
        exact stageFacet_insert_released
          k b a C T lam hb ha hCsub hTsub hcover hlam_pos hj0C hj0lt hiT hiTail
          (ih hTsub).2
  exact hAll S hSsub

/-- For positive budget and capacities, a stage facet with no lifted coordinates transfers to
the stage that releases and lifts a disjoint tail set whose capacities strictly exceed the
positive cover excess. -/
theorem stageFacet_lift_finset
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C S L : Finset (Fin n)) (lam : ℝ)
    (hb : 0 < b)
    (ha : ∀ j, 0 < a j)
    (hCsub : ∀ ⦃j : Fin n⦄, j ∈ C → j.1 < k)
    (hSsub : ∀ ⦃j : Fin n⦄, j ∈ S → k ≤ j.1)
    (hLsub : ∀ ⦃j : Fin n⦄, j ∈ L → k ≤ j.1)
    (hdisjoint : ∀ ⦃j : Fin n⦄, j ∈ L → j ∉ S)
    (hcover : C.sum a = b + lam)
    (hlam_pos : 0 < lam)
    (hLgt : ∀ ⦃j : Fin n⦄, j ∈ L → lam < a j)
    (hBase :
      (∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
          p ∈ convexHull ℝ (stageSet k b a S) →
            stageValue a C S ∅ lam p ≤ b) ∧
        IsFacetOf
          (convexHull ℝ (stageSet k b a S))
          (stageFace k b a C S ∅ lam)) :
    (∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
        p ∈ convexHull ℝ (stageSet k b a (S ∪ L)) →
          stageValue a C (S ∪ L) L lam p ≤ b) ∧
      IsFacetOf
        (convexHull ℝ (stageSet k b a (S ∪ L)))
        (stageFace k b a C (S ∪ L) L lam) := by
  -- Induct on the lifted set; the two tight profiles supply the two required face directions.
  have hAll :
      ∀ U : Finset (Fin n),
        (∀ ⦃j : Fin n⦄, j ∈ U → k ≤ j.1) →
        (∀ ⦃j : Fin n⦄, j ∈ U → j ∉ S) →
        (∀ ⦃j : Fin n⦄, j ∈ U → lam < a j) →
          (∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
              p ∈ convexHull ℝ (stageSet k b a (S ∪ U)) →
                stageValue a C (S ∪ U) U lam p ≤ b) ∧
            IsFacetOf
              (convexHull ℝ (stageSet k b a (S ∪ U)))
              (stageFace k b a C (S ∪ U) U lam) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
        intro _ _ _
        simpa using hBase
    | @insert i U hiU ih =>
        intro hInsertSub hInsertDisjoint hInsertLarge
        have hUsub : ∀ ⦃j : Fin n⦄, j ∈ U → k ≤ j.1 := by
          intro j hj
          exact hInsertSub (Finset.mem_insert_of_mem hj)
        have hUdisjoint : ∀ ⦃j : Fin n⦄, j ∈ U → j ∉ S := by
          intro j hj
          exact hInsertDisjoint (Finset.mem_insert_of_mem hj)
        have hULarge : ∀ ⦃j : Fin n⦄, j ∈ U → lam < a j := by
          intro j hj
          exact hInsertLarge (Finset.mem_insert_of_mem hj)
        have hiTail : k ≤ i.1 := hInsertSub (Finset.mem_insert_self i U)
        have hiS : i ∉ S := hInsertDisjoint (Finset.mem_insert_self i U)
        have hStageSub : ∀ ⦃j : Fin n⦄, j ∈ S ∪ U → k ≤ j.1 := by
          intro j hj
          rcases Finset.mem_union.mp hj with hjS | hjU
          · exact hSsub hjS
          · exact hUsub hjU
        have hUsubStage : U ⊆ S ∪ U := Finset.subset_union_right
        have hiStage : i ∉ S ∪ U := by
          intro hi
          rcases Finset.mem_union.mp hi with hiS' | hiU'
          · exact hiS hiS'
          · exact hiU hiU'
        have hiLarge : lam < a i := hInsertLarge (Finset.mem_insert_self i U)
        have hStep := stageFacet_insert_released_lifted
          k b a C (S ∪ U) U lam hb ha hCsub hStageSub hUsubStage hcover hlam_pos
          hiStage hiTail hiLarge (ih hUsub hUdisjoint hULarge).2
        -- The helper inserts the new coordinate on the left; union normalization gives the target.
        simpa [Finset.union_insert] using hStep
  exact hAll L hLsub hdisjoint hLgt

/-- For positive budget and capacities, let `C` be a head flow cover and `L` a set of tail
coordinates. If the cover excess is strictly below some capacity in `C` and every
capacity in `L`, the signed lifted flow-cover inequality is valid on the real convex
hull of the feasible set and its equality locus is a facet. -/
theorem lifted_inequality_defines_facet
    (k : ℕ)
    (b : ℝ) (a : Fin n → ℝ)
    (C L : Finset (Fin n))
    (hb : 0 < b)
    (ha : ∀ j, 0 < a j)
    (hCsub : ∀ ⦃j : Fin n⦄, j ∈ C → j.1 < k)
    (hC : IsFlowCover a b C)
    (hmax : ∃ j ∈ C, flow_cover_excess a b C < a j)
    (hLsub : ∀ ⦃j : Fin n⦄, j ∈ L → k ≤ j.1)
    (hLgt : ∀ ⦃j : Fin n⦄, j ∈ L → flow_cover_excess a b C < a j) :
    (∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
        p ∈ convexHull ℝ (flowSet k b a) →
          liftedValue k a C L (flow_cover_excess a b C) p ≤ b) ∧
      IsFacetOf
        (convexHull ℝ (flowSet k b a))
        (liftedFace k b a C L (flow_cover_excess a b C)) := by
  let lam := flow_cover_excess a b C
  have hlam_pos : 0 < lam := by
    change 0 < flow_cover_excess a b C
    exact flow_cover_excess_pos a b C hC
  have hlam_nonneg : 0 ≤ lam := le_of_lt hlam_pos
  have hCnonempty : C.Nonempty := flow_cover_nonempty a b C (le_of_lt hb) hC
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦ (ha j).le
  have hcover : C.sum a = b + lam := by
    -- Rewrite the textbook excess parameter back to the source equality `∑_{j ∈ C} a_j = b + λ`.
    change C.sum a = b + flow_cover_excess a b C
    rw [flow_cover_excess_eq_sum_sub]
    linarith
  have hZeroTailFacet :
      (∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
          p ∈ convexHull ℝ (stageSet k b a ∅) →
            stageValue a C ∅ ∅ lam p ≤ b) ∧
        IsFacetOf
          (convexHull ℝ (stageSet k b a ∅))
          (stageFace k b a C ∅ ∅ lam) := by
    -- Apply the base flow-cover facet to the truncated capacities.
    have hmax_lam : ∃ j ∈ C, lam < a j := by
      change ∃ j ∈ C, flow_cover_excess a b C < a j
      exact hmax
    exact stageFace_empty_valid_and_isFacet k b a C lam ha_nonneg hC hCnonempty hCsub
      hmax_lam hcover
  rcases hmax with ⟨j0, hj0C, hj0lt⟩
  -- Release the unlifted tail coordinates first, then release and lift the remaining tails.
  have hReleasedSub :
      ∀ ⦃j : Fin n⦄, j ∈ tailIndices k \ L → k ≤ j.1 := by
    intro j hj
    exact (mem_tailIndices_iff k j).mp (Finset.mem_sdiff.mp hj).1
  have hReleasedStage := stageFacet_release_finset
    k b a C (tailIndices k \ L) lam hb ha hCsub hReleasedSub hcover
    hlam_pos hj0C hj0lt hZeroTailFacet
  have hReleasedDisjoint :
      ∀ ⦃j : Fin n⦄, j ∈ L → j ∉ tailIndices k \ L := by
    intro j hjL hjDiff
    exact (Finset.mem_sdiff.mp hjDiff).2 hjL
  have hLiftedStage := stageFacet_lift_finset
    k b a C (tailIndices k \ L) L lam hb ha hCsub hReleasedSub hLsub
    hReleasedDisjoint hcover hlam_pos (fun j hj ↦ hLgt hj) hReleasedStage
  have hFullStage :
      (tailIndices k \ L) ∪ L = tailIndices k := by
    ext i
    constructor
    · intro hi
      rcases Finset.mem_union.mp hi with hiDiff | hiL
      · exact (Finset.mem_sdiff.mp hiDiff).1
      · exact (mem_tailIndices_iff k i).mpr (hLsub hiL)
    · intro hiTail
      by_cases hiL : i ∈ L
      · exact Finset.mem_union_right _ hiL
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hiTail, hiL⟩)
  have hLiftedFull :
      (∀ ⦃p : (Fin n → ℝ) × (Fin n → ℝ)⦄,
          p ∈ convexHull ℝ
            (stageSet k b a (tailIndices k)) →
            stageValue a C (tailIndices k) L lam p ≤ b) ∧
        IsFacetOf
          (convexHull ℝ (stageSet k b a (tailIndices k)))
          (stageFace k b a C (tailIndices k) L lam) := by
    simpa only [hFullStage] using hLiftedStage
  refine ⟨?_, ?_⟩
  · intro p hp
    have hpStage :
        p ∈ convexHull ℝ (stageSet k b a (tailIndices k)) := by
      rwa [stageSet_tail_eq_flowSet]
    have hvalue := hLiftedFull.1 hpStage
    -- At the full stage the staged functional is the lifted inequality from the statement.
    rwa [stageValue_tail_eq_liftedValue] at hvalue
  · -- The same two full-stage rewrites identify both the ambient set and the equality face.
    simpa only [stageSet_tail_eq_flowSet,
      stageFace_tail_eq_liftedFace] using hLiftedFull.2

end SignedFlowCover
