/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.Homogenization.Recession
public import ReasLib.Analysis.Convex.RecessionCone.Lineality
import ReasLib.Analysis.Convex.RecessionCone.MinkowskiSum
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import ReasLib.Analysis.Convex.ConvexHull
import ReasLib.Analysis.Convex.RecessionCone.WeightedSum

/-!
# Sums of homogenized cones

For a finite nonempty family of nonempty convex sets, the cone over the
convex hull of the union and the Minkowski sum of the individual height-one
cones have the same closure. For closed bases, a condition on zero sums of
recession directions allows this closure to be computed as the sum of the
closed cones. Its height-one slice describes the closed convex hull by
weighted Minkowski sums, with each zero weight contributing the corresponding
recession cone. Its height-zero slice gives the recession cone of the hull's
closure. A common recession cone ensures that the hull is already closed and
has that same recession cone.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 9.
-/

public section

open scoped Pointwise BigOperators

namespace EuclideanSpace

/-- For a nonempty finite family of nonempty convex sets, the closure of the
height-one cone over the convex hull of their union equals the closure of the
Minkowski sum of their height-one cones. -/
lemma closure_heightOneCone_convexHull_iUnion (n m : ℕ)
    (C : Fin (Nat.succ m) → Set (EuclideanSpace ℝ (Fin n)))
    (hCne : ∀ i, (C i).Nonempty) (hCconv : ∀ i, Convex ℝ (C i)) :
    closure (heightOneCone (convexHull ℝ (⋃ i, C i)) : Set (EuclideanSpace ℝ (Fin (1 + n)))) =
      closure (∑ i, (heightOneCone (C i) : Set (EuclideanSpace ℝ (Fin (1 + n))))) := by
  apply subset_antisymm
  · have hsubset : (heightOneCone (convexHull ℝ (⋃ i, C i)) : Set (EuclideanSpace ℝ (Fin (1 + n)))) ⊆
        closure (∑ i, (heightOneCone (C i) : Set (EuclideanSpace ℝ (Fin (1 + n))))) :=
      K0_subset_closure_sum_cones n m C hCne hCconv
    simpa only [closure_closure] using closure_mono hsubset
  · exact closure_mono (sum_cones_subset_K0 n m C)

/-- For nonempty closed convex bases, the zero-sum lineality condition on their recession
directions implies the zero-sum lineality condition on the closures of their height-one cones. -/
lemma lineality_of_zero_sum_closure_heightOneCones {n m : Nat}
    (C : Fin m → Set (EuclideanSpace Real (Fin n)))
    (hCne : ∀ i, Set.Nonempty (C i)) (hCclosed : ∀ i, IsClosed (C i))
    (hCconv : ∀ i, Convex Real (C i))
    (hlineal :
      ∀ z : Fin m → EuclideanSpace Real (Fin n),
        (∀ i, z i ∈ Set.rayRecessionCone ℝ (C i)) →
        (∑ i, z i) = 0 →
        ∀ i, z i ∈ Set.linealitySpace (C i)) :
    ∀ z : Fin m → EuclideanSpace Real (Fin (1 + n)),
      (∀ i, z i ∈ closure (heightOneCone (C i) : Set (EuclideanSpace ℝ (Fin (1 + n))))) →
      (∑ i, z i) = 0 →
      ∀ i, z i ∈ Set.linealitySpace (closure (heightOneCone (C i) : Set (EuclideanSpace ℝ (Fin (1 + n))))) := by
  classical
  let K := fun i => (heightOneCone (C i) : Set (EuclideanSpace ℝ (Fin (1 + n))))
  intro z hz hsum i
  have hfirst_nonneg :
      ∀ i, ∀ v, v ∈ closure (K i) → 0 ≤ headCoord v := by
    intro i v hv
    exact
      headCoord_nonneg_of_mem_closure_heightOneCone (n := n) (C := C i) (hCne i) (hCclosed i)
        (hCconv i) v hv
  have hfirst_sum :
      headCoord (Finset.univ.sum (fun i => z i)) =
        Finset.univ.sum (fun i => headCoord (z i)) := by
    simp [headCoord]
  have hfirst_sum0 :
      Finset.univ.sum (fun i => headCoord (z i)) = 0 := by
    have hsum0' : headCoord (Finset.univ.sum (fun i => z i)) = 0 := by
      have := congrArg headCoord hsum
      simpa [headCoord] using this
    simpa [hfirst_sum] using hsum0'
  have hfirst0 : ∀ i, headCoord (z i) = 0 := by
    have hnonneg :
        ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ headCoord (z i) := by
      intro i hi
      exact hfirst_nonneg i (z i) (hz i)
    have hzero :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hfirst_sum0
    intro i
    exact hzero i (by simp)
  have htail_rec : ∀ i, tailCoords (z i) ∈ Set.rayRecessionCone ℝ (C i) := by
    intro i
    exact
      tail_mem_recessionCone_of_mem_closure_K_first_zero (n := n) (C := C i)
        (hCclosed i) (hCconv i) (z i) (hz i) (hfirst0 i)
  have htail_sum :
      tailCoords (Finset.univ.sum (fun i => z i)) =
        Finset.univ.sum (fun i => tailCoords (z i)) := by
    apply (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).injective
    funext j
    simp [tailCoords]
  have htail_sum0 :
      Finset.univ.sum (fun i => tailCoords (z i)) = 0 := by
    have hsum0' : tailCoords (Finset.univ.sum (fun i => z i)) = 0 := by
      have := congrArg tailCoords hsum
      simpa [tailCoords, Pi.zero_def] using this
    simpa [htail_sum] using hsum0'
  have htail_lineal : ∀ i, tailCoords (z i) ∈ Set.linealitySpace (C i) :=
    hlineal (fun i => tailCoords (z i)) htail_rec htail_sum0
  have htail_rec_neg : ∀ i, -tailCoords (z i) ∈ Set.rayRecessionCone ℝ (C i) := by
    intro i
    have hmem : tailCoords (z i) ∈ (-Set.rayRecessionCone ℝ (C i)) ∩ Set.rayRecessionCone ℝ (C i) := by
      simpa [Set.linealitySpace] using htail_lineal i
    have hneg : tailCoords (z i) ∈ -Set.rayRecessionCone ℝ (C i) := hmem.1
    simpa [Set.mem_neg] using hneg
  have hKne : ∀ i, Set.Nonempty (K i) := by
    intro i
    exact
      heightOneCone_nonempty (n := n) (C := C i) (hCne i)
  have hKcone :
      ∀ i,
        IsConvexCone (1 + n)
          (Set.image (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))) (K i)) := by
    intro i
    exact isConvexCone_image_heightOneCone (C := C i)
  have hrec_eq :
      ∀ i, Set.rayRecessionCone ℝ (closure (K i)) = closure (K i) := by
    intro i
    exact recessionCone_closure_eq_of_convexCone (K := K i) (hKne i) (hKcone i)
  have hlineal_eq :
      ∀ i, Set.linealitySpace (closure (K i)) = closure (K i) ∩ -closure (K i) := by
    intro i
    exact Set.linealitySpace_eq_inter_of_recessionCone_eq (C := closure (K i)) (hrec_eq i)
  have hz_in : z i ∈ closure (K i) := hz i
  have hneg_in : -z i ∈ closure (K i) := by
    have hclosure :
        closure (K i) =
          K i ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (C i)} := by
      exact
        closure_cone_eq_union_recession (n := n) (C := C i) (hCne i) (hCclosed i)
          (hCconv i)
    have hfirst0' : headCoord (-z i) = 0 := by
      have hfirst_neg : headCoord (-z i) = -headCoord (z i) := by
        simp [headCoord]
      simpa [hfirst0 i] using hfirst_neg
    have htail_rec' : tailCoords (-z i) ∈ Set.rayRecessionCone ℝ (C i) := by
      have htail_eq : tailCoords (-z i) = -tailCoords (z i) := by
        apply (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).injective
        funext j
        simp [tailCoords]
      simpa [htail_eq] using htail_rec_neg i
    have hmem :
        -z i ∈ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (C i)} := by
      exact ⟨hfirst0', htail_rec'⟩
    have : -z i ∈ K i ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (C i)} :=
      Or.inr hmem
    simpa [hclosure] using this
  have hz_inter : z i ∈ closure (K i) ∩ -closure (K i) := by
    refine ⟨hz_in, ?_⟩
    simpa [Set.mem_neg] using hneg_in
  change z i ∈ Set.linealitySpace (closure (K i))
  rwa [hlineal_eq i]

/-- The sum of the height-one cones has closure equal to the sum of their closures
when the bases are nonempty closed convex sets and each zero-sum family of recession
directions belongs coordinatewise to the lineality spaces of the bases. -/
lemma closure_sum_heightOneCones {n m : ℕ}
    (C : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (hCne : ∀ i, (C i).Nonempty) (hCclosed : ∀ i, IsClosed (C i))
    (hCconv : ∀ i, Convex ℝ (C i))
    (hlineal : ∀ z : Fin m → EuclideanSpace ℝ (Fin n),
      (∀ i, z i ∈ Set.rayRecessionCone ℝ (C i)) → (∑ i, z i) = 0 →
      ∀ i, z i ∈ Set.linealitySpace (C i)) :
    closure (∑ i, (heightOneCone (C i) : Set (EuclideanSpace ℝ (Fin (1 + n))))) =
      ∑ i, closure (heightOneCone (C i) : Set (EuclideanSpace ℝ (Fin (1 + n)))) := by
  exact closure_sum_eq_sum_closure_of_convexCone_sum_zero_lineality _
    (fun i => heightOneCone_nonempty (hCne i))
    (fun _ => isConvexCone_image_heightOneCone)
    (lineality_of_zero_sum_closure_heightOneCones C hCne hCclosed hCconv hlineal)

/-- At height one, membership in the sum of the closed height-one cones over
nonempty closed convex sets is equivalent to membership of the tail in a weighted Minkowski sum.
The weights are nonnegative and sum to one, with recession cones at zero weights. -/
lemma mem_sum_closure_heightOneCones_at_one_iff {n m : Nat}
    (C : Fin m → Set (EuclideanSpace Real (Fin n)))
    (hCne : ∀ i, Set.Nonempty (C i)) (hCclosed : ∀ i, IsClosed (C i))
    (hCconv : ∀ i, Convex Real (C i)) :
    ∀ v, headCoord v = 1 →
      (v ∈ ∑ i, closure (heightOneCone (C i) : Set (EuclideanSpace ℝ (Fin (1 + n)))) ↔
        ∃ (lam : Fin m → ℝ), (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i) = 1 ∧
          tailCoords v ∈ ∑ i, (if lam i = 0 then Set.rayRecessionCone ℝ (C i) else lam i • (C i))) := by
  classical
  let K := fun i => (heightOneCone (C i) : Set (EuclideanSpace ℝ (Fin (1 + n))))
  change ∀ v, headCoord v = 1 →
      (v ∈ ∑ i, closure (K i) ↔
        ∃ (lam : Fin m → ℝ), (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i) = 1 ∧
          tailCoords v ∈ ∑ i, (if lam i = 0 then Set.rayRecessionCone ℝ (C i) else lam i • (C i)))
  intro v hv1
  have hfirst_nonneg :
      ∀ i, ∀ v, v ∈ closure (K i) → 0 ≤ headCoord v := by
    intro i v hv
    exact
      headCoord_nonneg_of_mem_closure_heightOneCone (n := n) (C := C i) (hCne i) (hCclosed i)
        (hCconv i) v hv
  constructor
  · intro hvsum
    rcases
        (Set.mem_finsetSum (t := (Finset.univ : Finset (Fin m)))
            (f := fun i => closure (K i)) (a := v)).1 hvsum with ⟨z, hzmem, hsum⟩
    have hzmem' : ∀ i, z i ∈ closure (K i) := by
      intro i
      exact hzmem (i := i) (by simp)
    let lam : Fin m → ℝ := fun i => headCoord (z i)
    have hlam_nonneg : ∀ i, 0 ≤ lam i := by
      intro i
      exact hfirst_nonneg i (z i) (hzmem' i)
    have hfirst_sum :
        headCoord (∑ i, z i) = ∑ i, headCoord (z i) := by
      simp [headCoord]
    have hsum_lam : (∑ i, lam i) = 1 := by
      have hsum' : headCoord (∑ i, z i) = headCoord v := by
        simpa using congrArg headCoord hsum
      calc
        ∑ i, lam i = headCoord (∑ i, z i) := by simp [lam, hfirst_sum]
        _ = headCoord v := hsum'
        _ = 1 := hv1
    have htail_sum :
        tailCoords (∑ i, z i) = ∑ i, tailCoords (z i) := by
      apply (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).injective
      funext j
      simp [tailCoords]
    have htail_sum' : ∑ i, tailCoords (z i) = tailCoords v := by
      have hsum' : tailCoords (∑ i, z i) = tailCoords v := by
        simpa [tailCoords] using congrArg tailCoords hsum
      exact htail_sum.symm.trans hsum'
    have htail_mem :
        ∀ i, tailCoords (z i) ∈
          (if lam i = 0 then Set.rayRecessionCone ℝ (C i) else lam i • (C i)) := by
      intro i
      by_cases hzero : lam i = 0
      · have hfirst0 : headCoord (z i) = 0 := by simp [lam, hzero]
        have htail_rec :
            tailCoords (z i) ∈ Set.rayRecessionCone ℝ (C i) := by
          exact
            tail_mem_recessionCone_of_mem_closure_K_first_zero (n := n) (C := C i)
              (hCclosed i) (hCconv i) (z i) (hzmem' i) hfirst0
        simpa [hzero] using htail_rec
      · have hpos : 0 < lam i := lt_of_le_of_ne (hlam_nonneg i) (Ne.symm hzero)
        have hzK :
            z i ∈ K i := by
          exact
            mem_K_of_mem_closure_K_first_pos (n := n) (C := C i) (hCclosed i) (hCconv i)
              (z i) (hzmem' i) hpos
        have hmem :
            0 < headCoord (z i) ∧ tailCoords (z i) ∈ (headCoord (z i)) • C i := by
          have hmem' :
              z i ∈ K i ↔
                0 < headCoord (z i) ∧ tailCoords (z i) ∈ (headCoord (z i)) • C i := by
            exact
              mem_K_iff_first_tail (n := n) (C := C i) (hCconv i) (v := z i)
          exact (hmem').1 hzK
        have htail_mem' : tailCoords (z i) ∈ lam i • C i := by
          simpa [lam] using hmem.2
        simpa [hzero] using htail_mem'
    have hmem_sum :
        tailCoords v ∈
          ∑ i, (if lam i = 0 then Set.rayRecessionCone ℝ (C i) else lam i • (C i)) := by
      refine (Set.mem_finsetSum (t := (Finset.univ : Finset (Fin m)))
        (f := fun i => (if lam i = 0 then Set.rayRecessionCone ℝ (C i) else lam i • (C i)))
        (a := tailCoords v)).2 ?_
      refine ⟨fun i => tailCoords (z i), ?_, ?_⟩
      · intro i hi
        exact htail_mem i
      · simp [htail_sum']
    exact ⟨lam, hlam_nonneg, hsum_lam, hmem_sum⟩
  · rintro ⟨lam, hlam, hsum_lam, htail_mem⟩
    rcases
        (Set.mem_finsetSum (t := (Finset.univ : Finset (Fin m)))
          (f := fun i =>
            (if lam i = 0 then Set.rayRecessionCone ℝ (C i) else lam i • (C i)))
          (a := tailCoords v)).1 htail_mem with ⟨x, hxmem, hxsum⟩
    let append :
        EuclideanSpace Real (Fin 1) → EuclideanSpace Real (Fin n) →
          EuclideanSpace Real (Fin (1 + n)) :=
      fun y z =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))).symm
          ((Fin.appendIsometry 1 n)
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)) y,
             (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) z))
    let y : Fin m → EuclideanSpace Real (Fin 1) :=
      fun i => (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ => lam i)
    let z : Fin m → EuclideanSpace Real (Fin (1 + n)) :=
      fun i => append (y i) (x i)
    have hfirst_tail_z :
        ∀ i, headCoord (z i) = lam i ∧ tailCoords (z i) = x i := by
      intro i
      have h := first_tail_append (n := n) (y := y i) (z := x i)
      simpa [append, y, z, headCoord, tailCoords] using h
    have hfirst_z : ∀ i, headCoord (z i) = lam i := fun i => (hfirst_tail_z i).1
    have htail_z : ∀ i, tailCoords (z i) = x i := fun i => (hfirst_tail_z i).2
    have hzmem :
        ∀ i, z i ∈ closure (K i) := by
      intro i
      by_cases hzero : lam i = 0
      · have hxrec : x i ∈ Set.rayRecessionCone ℝ (C i) := by
          have := hxmem (i := i) (by simp)
          simpa [hzero] using this
        have hclosure :
            closure (K i) =
              K i ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (C i)} := by
          exact
            closure_cone_eq_union_recession (n := n) (C := C i) (hCne i) (hCclosed i)
              (hCconv i)
        have hmem :
            z i ∈ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (C i)} := by
          refine ⟨?_, ?_⟩
          · simp [hfirst_z i, hzero]
          · simpa [htail_z i] using hxrec
        have :
            z i ∈ K i ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (C i)} :=
          Or.inr hmem
        simpa [hclosure] using this
      · have hpos : 0 < lam i := lt_of_le_of_ne (hlam i) (Ne.symm hzero)
        have hxmem' :
            x i ∈ lam i • C i := by
          have := hxmem (i := i) (by simp)
          simpa [hzero] using this
        rcases hxmem' with ⟨x0, hx0C, hx0eq⟩
        have htail_mem : tailCoords (z i) ∈ (lam i) • C i := by
          refine ⟨x0, hx0C, ?_⟩
          calc
            lam i • x0 = x i := hx0eq
            _ = tailCoords (z i) := (htail_z i).symm
        have hzK :
            z i ∈ K i := by
          have hmem :
              0 < headCoord (z i) ∧ tailCoords (z i) ∈ (headCoord (z i)) • C i := by
            refine ⟨?_, ?_⟩
            · simpa [hfirst_z i] using hpos
            · simpa [hfirst_z i] using htail_mem
          have hmem' :
              z i ∈ K i ↔
                0 < headCoord (z i) ∧ tailCoords (z i) ∈ (headCoord (z i)) • C i := by
            exact
              mem_K_iff_first_tail (n := n) (C := C i) (hCconv i) (v := z i)
          exact (hmem').2 hmem
        exact subset_closure hzK
    have hfirst_sum :
        headCoord (∑ i, z i) = ∑ i, headCoord (z i) := by
      simp [headCoord]
    have htail_sum :
        tailCoords (∑ i, z i) = ∑ i, tailCoords (z i) := by
      apply (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).injective
      funext j
      simp [tailCoords]
    have hfirst_eq : headCoord (∑ i, z i) = headCoord v := by
      calc
        headCoord (∑ i, z i) = ∑ i, headCoord (z i) := hfirst_sum
        _ = ∑ i, lam i := by simp [hfirst_z]
        _ = 1 := hsum_lam
        _ = headCoord v := by simp [hv1]
    have htail_eq : tailCoords (∑ i, z i) = tailCoords v := by
      calc
        tailCoords (∑ i, z i) = ∑ i, tailCoords (z i) := htail_sum
        _ = ∑ i, x i := by simp [htail_z]
        _ = tailCoords v := by simp [hxsum]
    have hsum_z : ∑ i, z i = v :=
      eq_of_headCoord_tailCoords_eq n _ _ hfirst_eq htail_eq
    refine
      (Set.mem_finsetSum (t := (Finset.univ : Finset (Fin m)))
          (f := fun i => closure (K i)) (a := v)).2 ?_
    refine ⟨z, ?_, hsum_z⟩
    intro i hi
    exact hzmem (i := i)

/-- At height zero, membership in the sum of the closed height-one cones over
nonempty closed convex sets is equivalent to membership of the tail in the sum of the
base recession cones. -/
lemma mem_sum_closure_heightOneCones_at_zero_iff {n m : Nat}
    (C : Fin m → Set (EuclideanSpace Real (Fin n)))
    (hCne : ∀ i, Set.Nonempty (C i)) (hCclosed : ∀ i, IsClosed (C i))
    (hCconv : ∀ i, Convex Real (C i)) :
    ∀ v, headCoord v = 0 →
      (v ∈ ∑ i, closure (heightOneCone (C i) : Set (EuclideanSpace ℝ (Fin (1 + n)))) ↔ tailCoords v ∈ ∑ i, Set.rayRecessionCone ℝ (C i)) := by
  classical
  let K := fun i => (heightOneCone (C i) : Set (EuclideanSpace ℝ (Fin (1 + n))))
  change ∀ v, headCoord v = 0 →
      (v ∈ ∑ i, closure (K i) ↔ tailCoords v ∈ ∑ i, Set.rayRecessionCone ℝ (C i))
  intro v hv0
  have hfirst_nonneg :
      ∀ i, ∀ v, v ∈ closure (K i) → 0 ≤ headCoord v := by
    intro i v hv
    exact
      headCoord_nonneg_of_mem_closure_heightOneCone (n := n) (C := C i) (hCne i) (hCclosed i)
        (hCconv i) v hv
  constructor
  · intro hvsum
    rcases
        (Set.mem_finsetSum (t := (Finset.univ : Finset (Fin m)))
            (f := fun i => closure (K i)) (a := v)).1 hvsum with ⟨z, hzmem, hsum⟩
    have hzmem' : ∀ i, z i ∈ closure (K i) := by
      intro i
      exact hzmem (i := i) (by simp)
    have hfirst_sum :
        headCoord (∑ i, z i) = ∑ i, headCoord (z i) := by
      simp [headCoord]
    have hsum0 : ∑ i, headCoord (z i) = 0 := by
      have hsum' : headCoord (∑ i, z i) = headCoord v := by
        simpa using congrArg headCoord hsum
      calc
        ∑ i, headCoord (z i) = headCoord (∑ i, z i) := by simp [hfirst_sum]
        _ = headCoord v := hsum'
        _ = 0 := hv0
    have hfirst0 : ∀ i, headCoord (z i) = 0 := by
      have hnonneg :
          ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ headCoord (z i) := by
        intro i hi
        exact hfirst_nonneg i (z i) (hzmem' i)
      have hzero :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum0
      intro i
      exact hzero i (by simp)
    have htail_rec : ∀ i, tailCoords (z i) ∈ Set.rayRecessionCone ℝ (C i) := by
      intro i
      exact
        tail_mem_recessionCone_of_mem_closure_K_first_zero (n := n) (C := C i)
          (hCclosed i) (hCconv i) (z i) (hzmem' i) (hfirst0 i)
    have htail_sum :
        tailCoords (∑ i, z i) = ∑ i, tailCoords (z i) := by
      apply (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).injective
      funext j
      simp [tailCoords]
    have htail_sum' : ∑ i, tailCoords (z i) = tailCoords v := by
      have hsum' : tailCoords (∑ i, z i) = tailCoords v := by
        simpa [tailCoords] using congrArg tailCoords hsum
      exact htail_sum.symm.trans hsum'
    refine (Set.mem_finsetSum (t := (Finset.univ : Finset (Fin m)))
      (f := fun i => Set.rayRecessionCone ℝ (C i)) (a := tailCoords v)).2 ?_
    refine ⟨fun i => tailCoords (z i), ?_, ?_⟩
    · intro i hi
      exact htail_rec i
    · simp [htail_sum']
  · intro hvsum
    rcases
        (Set.mem_finsetSum (t := (Finset.univ : Finset (Fin m)))
            (f := fun i => Set.rayRecessionCone ℝ (C i)) (a := tailCoords v)).1 hvsum with
      ⟨x, hxmem, hxsum⟩
    let y0 : EuclideanSpace Real (Fin 1) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ => (0 : ℝ))
    let append :
        EuclideanSpace Real (Fin 1) → EuclideanSpace Real (Fin n) →
          EuclideanSpace Real (Fin (1 + n)) :=
      fun y z =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))).symm
          ((Fin.appendIsometry 1 n)
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)) y,
             (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) z))
    let z : Fin m → EuclideanSpace Real (Fin (1 + n)) :=
      fun i => append y0 (x i)
    have hfirst_tail_z :
        ∀ i, headCoord (z i) = 0 ∧ tailCoords (z i) = x i := by
      intro i
      have h := first_tail_append (n := n) (y := y0) (z := x i)
      simpa [append, z, headCoord, tailCoords, y0] using h
    have hfirst_z : ∀ i, headCoord (z i) = 0 := fun i => (hfirst_tail_z i).1
    have htail_z : ∀ i, tailCoords (z i) = x i := fun i => (hfirst_tail_z i).2
    have hzmem :
        ∀ i, z i ∈ closure (K i) := by
      intro i
      have hxrec : x i ∈ Set.rayRecessionCone ℝ (C i) := by
        exact hxmem (i := i) (by simp)
      have hclosure :
          closure (K i) =
            K i ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (C i)} := by
        exact
          closure_cone_eq_union_recession (n := n) (C := C i) (hCne i) (hCclosed i)
            (hCconv i)
      have hmem :
          z i ∈ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (C i)} := by
        refine ⟨hfirst_z i, ?_⟩
        simpa [htail_z i] using hxrec
      have :
          z i ∈ K i ∪ {v | headCoord v = 0 ∧ tailCoords v ∈ Set.rayRecessionCone ℝ (C i)} :=
        Or.inr hmem
      simpa [hclosure] using this
    have hfirst_sum :
        headCoord (∑ i, z i) = ∑ i, headCoord (z i) := by
      simp [headCoord]
    have htail_sum :
        tailCoords (∑ i, z i) = ∑ i, tailCoords (z i) := by
      apply (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).injective
      funext j
      simp [tailCoords]
    have hfirst_eq : headCoord (∑ i, z i) = headCoord v := by
      calc
        headCoord (∑ i, z i) = ∑ i, headCoord (z i) := hfirst_sum
        _ = 0 := by simp [hfirst_z]
        _ = headCoord v := by simp [hv0]
    have htail_eq : tailCoords (∑ i, z i) = tailCoords v := by
      calc
        tailCoords (∑ i, z i) = ∑ i, tailCoords (z i) := htail_sum
        _ = ∑ i, x i := by simp [htail_z]
        _ = tailCoords v := by simp [hxsum]
    have hsum_z : ∑ i, z i = v :=
      eq_of_headCoord_tailCoords_eq n _ _ hfirst_eq htail_eq
    refine
      (Set.mem_finsetSum (t := (Finset.univ : Finset (Fin m)))
          (f := fun i => closure (K i)) (a := v)).2 ?_
    refine ⟨z, ?_, hsum_z⟩
    intro i hi
    exact hzmem (i := i)

/-- For a nonempty finite family of nonempty closed convex sets, suppose that every
zero sum of recession directions consists of lineality directions. The closure of the convex hull
of the union is the union of the weighted Minkowski sums with nonnegative weights summing to one,
using the entire member recession cone at each zero weight. The recession cone of this closure is
the Minkowski sum of the member recession cones. -/
theorem closure_convexHull_iUnion_eq_weightedSum_and_recessionCone
    {n m : Nat} (C : Fin m → Set (EuclideanSpace Real (Fin n)))
    (hCne : ∀ i, Set.Nonempty (C i)) (hCclosed : ∀ i, IsClosed (C i))
    (hCconv : ∀ i, Convex Real (C i))
    (hlineal :
      ∀ z : Fin m → EuclideanSpace Real (Fin n),
        (∀ i, z i ∈ Set.rayRecessionCone ℝ (C i)) →
        (∑ i, z i) = 0 →
        ∀ i, z i ∈ Set.linealitySpace (C i))
    (hm : 0 < m) :
    let C0 : Set (EuclideanSpace Real (Fin n)) := convexHull Real (⋃ i, C i)
    closure C0 =
      ⋃ (lam : Fin m → ℝ)
        (_ : (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i) = 1),
        (∑ i, (if lam i = 0 then Set.rayRecessionCone ℝ (C i) else lam i • (C i))) ∧
      Set.rayRecessionCone ℝ (closure C0) = ∑ i, Set.rayRecessionCone ℝ (C i) := by
  classical
  -- Unfold the `let`-binding for `C0` to keep the proof structured.
  dsimp
  rcases Nat.exists_eq_succ_of_ne_zero (ne_of_gt hm) with ⟨m', rfl⟩
  let C0 : Set (EuclideanSpace Real (Fin n)) := convexHull Real (⋃ i, C i)
  let coords : EuclideanSpace Real (Fin (1 + n)) → (Fin (1 + n) → Real) :=
    EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))
  let first : EuclideanSpace Real (Fin (1 + n)) → Real := fun v => coords v 0
  let tail : EuclideanSpace Real (Fin (1 + n)) → EuclideanSpace Real (Fin n) :=
    fun v =>
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm
        (fun i => coords v (Fin.natAdd 1 i))
  let S : Fin (Nat.succ m') → Set (EuclideanSpace Real (Fin (1 + n))) :=
    fun i => {v | first v = 1 ∧ tail v ∈ C i}
  let K : Fin (Nat.succ m') → Set (EuclideanSpace Real (Fin (1 + n))) :=
    fun i => (ConvexCone.hull Real (S i) : Set (EuclideanSpace Real (Fin (1 + n))))
  let S0 : Set (EuclideanSpace Real (Fin (1 + n))) := {v | first v = 1 ∧ tail v ∈ C0}
  let K0 : Set (EuclideanSpace Real (Fin (1 + n))) :=
    (ConvexCone.hull Real S0 : Set (EuclideanSpace Real (Fin (1 + n))))
  have hclosure_sum :
      closure (∑ i, K i) = ∑ i, closure (K i) := by
    simpa [coords, first, tail, S, K,
      EuclideanSpace.heightOneCone, EuclideanSpace.headCoord, EuclideanSpace.tailCoords] using
      (EuclideanSpace.closure_sum_heightOneCones (n := n) (m := Nat.succ m') (C := C) hCne hCclosed
        hCconv
        hlineal)
  have hC0conv : Convex Real C0 := by
    simpa [C0] using (convex_convexHull (𝕜 := Real) (s := ⋃ i, C i))
  have hC0ne : Set.Nonempty C0 := by
    rcases hCne (0 : Fin (Nat.succ m')) with ⟨x, hx⟩
    have hne_union : (⋃ i, C i).Nonempty := by
      refine ⟨x, ?_⟩
      exact Set.mem_iUnion.mpr ⟨0, hx⟩
    simpa [C0] using (hne_union.convexHull (𝕜 := Real))
  have hclosure_cone :
      closure K0 = closure (∑ i, K i) := by
    simpa [C0, coords, first, tail, S0, K0, S, K,
      EuclideanSpace.heightOneCone, EuclideanSpace.headCoord, EuclideanSpace.tailCoords] using
      (EuclideanSpace.closure_heightOneCone_convexHull_iUnion (n := n) (m := m') (C := C)
        hCne hCconv)
  have hclosureK0 : closure K0 = ∑ i, closure (K i) := hclosure_cone.trans hclosure_sum
  have hslice :
      closure C0 =
        {x | ∃ v, v ∈ closure K0 ∧ first v = 1 ∧ tail v = x} := by
    simpa [C0, coords, first, tail, S0, K0,
      EuclideanSpace.heightOneCone, EuclideanSpace.headCoord, EuclideanSpace.tailCoords] using
      (EuclideanSpace.closure_eq_tail_slice_one_closure_heightOneCone (n := n) (C0 := C0) hC0conv)
  have hslice_sum :
      ∀ v, first v = 1 →
        (v ∈ ∑ i, closure (K i) ↔
          ∃ (lam : Fin (Nat.succ m') → ℝ), (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i) = 1 ∧
            tail v ∈
              ∑ i, (if lam i = 0 then Set.rayRecessionCone ℝ (C i) else lam i • (C i))) := by
    intro v hv1
    simpa [coords, first, tail, S, K,
      EuclideanSpace.heightOneCone, EuclideanSpace.headCoord, EuclideanSpace.tailCoords] using
      (EuclideanSpace.mem_sum_closure_heightOneCones_at_one_iff (n := n) (m := Nat.succ m') (C := C)
        hCne hCclosed hCconv v hv1)
  have hslice_sum0 :
      ∀ v, first v = 0 →
        (v ∈ ∑ i, closure (K i) ↔ tail v ∈ ∑ i, Set.rayRecessionCone ℝ (C i)) := by
    intro v hv0
    simpa [coords, first, tail, S, K,
      EuclideanSpace.heightOneCone, EuclideanSpace.headCoord, EuclideanSpace.tailCoords] using
      (EuclideanSpace.mem_sum_closure_heightOneCones_at_zero_iff (n := n) (m := Nat.succ m') (C := C)
        hCne hCclosed hCconv v hv0)
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · intro hx
      have hx' := hx
      rw [hslice] at hx'
      rcases hx' with ⟨v, hvcl, hv1, hvx⟩
      have hvsum : v ∈ ∑ i, closure (K i) := by
        simpa [hclosureK0] using hvcl
      rcases (hslice_sum v hv1).1 hvsum with ⟨lam, hlam, hsum_lam, htail_mem⟩
      refine Set.mem_iUnion.2 ?_
      refine ⟨lam, ?_⟩
      refine Set.mem_iUnion.2 ?_
      refine ⟨⟨hlam, hsum_lam⟩, ?_⟩
      simpa [hvx] using htail_mem
    · intro hx
      rcases (Set.mem_iUnion.1 hx) with ⟨lam, hx⟩
      rcases (Set.mem_iUnion.1 hx) with ⟨hlam, htail_mem⟩
      let y0 : EuclideanSpace Real (Fin 1) :=
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ => (1 : ℝ))
      let append :
          EuclideanSpace Real (Fin 1) → EuclideanSpace Real (Fin n) →
            EuclideanSpace Real (Fin (1 + n)) :=
        fun y z =>
          (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))).symm
            ((Fin.appendIsometry 1 n)
              ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)) y,
               (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) z))
      let v : EuclideanSpace Real (Fin (1 + n)) := append y0 x
      have hv1 : first v = 1 ∧ tail v = x := by
        have h := first_tail_append (n := n) (y := y0) (z := x)
        simpa [coords, first, tail, append, v, y0] using h
      have hvsum : v ∈ ∑ i, closure (K i) := by
        exact (hslice_sum v hv1.1).2 ⟨lam, hlam.1, hlam.2, by simpa [hv1.2] using htail_mem⟩
      have hvcl : v ∈ closure K0 := by
        simpa [hclosureK0] using hvsum
      have hx' : x ∈ {x | ∃ v, v ∈ closure K0 ∧ first v = 1 ∧ tail v = x} := by
        exact ⟨v, hvcl, hv1.1, hv1.2⟩
      have : x ∈ closure C0 := by
        rw [hslice]
        exact hx'
      exact this
  · ext x
    constructor
    · intro hx
      let y0 : EuclideanSpace Real (Fin 1) :=
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ => (0 : ℝ))
      let append :
          EuclideanSpace Real (Fin 1) → EuclideanSpace Real (Fin n) →
            EuclideanSpace Real (Fin (1 + n)) :=
        fun y z =>
          (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))).symm
            ((Fin.appendIsometry 1 n)
              ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)) y,
               (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) z))
      let v : EuclideanSpace Real (Fin (1 + n)) := append y0 x
      have hv0 : first v = 0 ∧ tail v = x := by
        have h := first_tail_append (n := n) (y := y0) (z := x)
        simpa [coords, first, tail, append, v, y0] using h
      let S0bar : Set (EuclideanSpace Real (Fin (1 + n))) :=
        {v | first v = 1 ∧ tail v ∈ closure C0}
      let K0bar : Set (EuclideanSpace Real (Fin (1 + n))) :=
        (ConvexCone.hull Real S0bar : Set (EuclideanSpace Real (Fin (1 + n))))
      have hclosureKbar : closure K0 = closure K0bar := by
        simpa [coords, first, tail, S0, K0, S0bar, K0bar,
          EuclideanSpace.heightOneCone, EuclideanSpace.headCoord, EuclideanSpace.tailCoords] using
          (EuclideanSpace.closure_heightOneCone_closure (n := n) (C0 := C0))
      have hC0bar_ne : Set.Nonempty (closure C0) := hC0ne.closure
      have hclosure :
          closure K0bar =
            K0bar ∪ {v | first v = 0 ∧ tail v ∈ Set.rayRecessionCone ℝ (closure C0)} := by
        simpa [coords, first, tail, S0bar, K0bar,
          EuclideanSpace.heightOneCone, EuclideanSpace.headCoord, EuclideanSpace.tailCoords] using
          (closure_cone_eq_union_recession (n := n) (C := closure C0) hC0bar_ne isClosed_closure
            (Convex.closure hC0conv))
      have hvclbar : v ∈ closure K0bar := by
        have hvrec :
            v ∈ {v | first v = 0 ∧ tail v ∈ Set.rayRecessionCone ℝ (closure C0)} := by
          refine ⟨hv0.1, ?_⟩
          simpa [hv0.2] using hx
        have : v ∈ K0bar ∪ {v | first v = 0 ∧ tail v ∈ Set.rayRecessionCone ℝ (closure C0)} :=
          Or.inr hvrec
        simpa [hclosure] using this
      have hvcl : v ∈ closure K0 := by
        simpa [hclosureKbar] using hvclbar
      have hvsum : v ∈ ∑ i, closure (K i) := by
        simpa [hclosureK0] using hvcl
      have htail_mem : tail v ∈ ∑ i, Set.rayRecessionCone ℝ (C i) :=
        (hslice_sum0 v hv0.1).1 hvsum
      simpa [hv0.2] using htail_mem
    · intro hx
      let y0 : EuclideanSpace Real (Fin 1) :=
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ => (0 : ℝ))
      let append :
          EuclideanSpace Real (Fin 1) → EuclideanSpace Real (Fin n) →
            EuclideanSpace Real (Fin (1 + n)) :=
        fun y z =>
          (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (1 + n))).symm
            ((Fin.appendIsometry 1 n)
              ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)) y,
               (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) z))
      let v : EuclideanSpace Real (Fin (1 + n)) := append y0 x
      have hv0 : first v = 0 ∧ tail v = x := by
        have h := first_tail_append (n := n) (y := y0) (z := x)
        simpa [coords, first, tail, append, v, y0] using h
      have hvsum : v ∈ ∑ i, closure (K i) := by
        exact (hslice_sum0 v hv0.1).2 (by simpa [hv0.2] using hx)
      have hvcl : v ∈ closure K0 := by
        simpa [hclosureK0] using hvsum
      let S0bar : Set (EuclideanSpace Real (Fin (1 + n))) :=
        {v | first v = 1 ∧ tail v ∈ closure C0}
      let K0bar : Set (EuclideanSpace Real (Fin (1 + n))) :=
        (ConvexCone.hull Real S0bar : Set (EuclideanSpace Real (Fin (1 + n))))
      have hclosureKbar : closure K0 = closure K0bar := by
        simpa [coords, first, tail, S0, K0, S0bar, K0bar,
          EuclideanSpace.heightOneCone, EuclideanSpace.headCoord, EuclideanSpace.tailCoords] using
          (EuclideanSpace.closure_heightOneCone_closure (n := n) (C0 := C0))
      have hvclbar : v ∈ closure K0bar := by
        simpa [hclosureKbar] using hvcl
      have htail_rec : tail v ∈ Set.rayRecessionCone ℝ (closure C0) := by
        have hvCanonical : v ∈ closure (EuclideanSpace.heightOneCone (closure C0) : Set _) := by
          simpa only [coords, first, tail, S0bar, K0bar, EuclideanSpace.heightOneCone,
            EuclideanSpace.headCoord, EuclideanSpace.tailCoords] using hvclbar
        have hvZero : EuclideanSpace.headCoord v = 0 := by
          simpa only [coords, first, EuclideanSpace.headCoord] using hv0.1
        simpa only [coords, tail, EuclideanSpace.tailCoords] using
          (tail_mem_recessionCone_of_mem_closure_K_first_zero
            isClosed_closure hC0conv.closure v hvCanonical hvZero)
      simpa [hv0.2] using htail_rec

/-- The convex hull of the union of a nonempty finite family of nonempty closed
convex sets with a common recession cone is closed and has that same recession cone. -/
theorem convexHull_iUnion_closed_of_common_recessionCone {n m : Nat}
    (C : Fin m → Set (EuclideanSpace Real (Fin n))) (K : Set (EuclideanSpace Real (Fin n)))
    (hCne : ∀ i, Set.Nonempty (C i)) (hCclosed : ∀ i, IsClosed (C i))
    (hCconv : ∀ i, Convex Real (C i))
    (hK : ∀ i, Set.rayRecessionCone ℝ (C i) = K) (hm : 0 < m) :
    let C0 : Set (EuclideanSpace Real (Fin n)) := convexHull Real (⋃ i, C i)
    IsClosed C0 ∧ Set.rayRecessionCone ℝ C0 = K := by
  classical
  dsimp
  let C0 : Set (EuclideanSpace Real (Fin n)) := convexHull Real (⋃ i, C i)
  have hlineal :
      ∀ z : Fin m → EuclideanSpace Real (Fin n),
        (∀ i, z i ∈ Set.rayRecessionCone ℝ (C i)) →
        (∑ i, z i) = 0 →
        ∀ i, z i ∈ Set.linealitySpace (C i) := by
    intro z hz hsum
    have hzK : ∀ i, z i ∈ K := by
      intro i
      simpa [hK i] using hz i
    exact
      Set.linealitySpace_of_sum_zero_same_recession C K hK z hzK hsum
  have hmain :
      closure C0 =
          ⋃ (lam : Fin m → ℝ)
            (_ : (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i) = 1),
            ∑ i, (if lam i = 0 then Set.rayRecessionCone ℝ (C i) else lam i • C i) ∧
        Set.rayRecessionCone ℝ (closure C0) = ∑ i, Set.rayRecessionCone ℝ (C i) := by
    simpa [C0] using
      (closure_convexHull_iUnion_eq_weightedSum_and_recessionCone (C := C) hCne hCclosed
        hCconv hlineal hm)
  rcases hmain with ⟨hclosure, hrec⟩
  have hsubset : closure C0 ⊆ C0 := by
    intro x hx
    have hx' :
        x ∈
          ⋃ (lam : Fin m → ℝ)
            (_ : (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i) = 1),
            ∑ i, (if lam i = 0 then Set.rayRecessionCone ℝ (C i) else lam i • C i) := by
      simpa [hclosure] using hx
    rcases Set.mem_iUnion.1 hx' with ⟨lam, hx'⟩
    rcases Set.mem_iUnion.1 hx' with ⟨hlam, hxsum⟩
    rcases hlam with ⟨hlam_nonneg, hsum_lam⟩
    have hxsumK :
        x ∈ ∑ i, (if lam i = 0 then K else lam i • C i) := by
      simpa [hK] using hxsum
    have hxsum' :
        x ∈ ∑ i, lam i • C i := by
      exact
        Set.mem_weightedSum_of_mem_recessionWeightedSum C K hCne hK hlam_nonneg hsum_lam hxsumK
    have hxconv :
        x ∈ convexHull Real (⋃ i, C i) :=
      (weighted_sum_subset_convexHull (C := C) (lam := lam) hlam_nonneg hsum_lam) hxsum'
    simpa [C0] using hxconv
  have hclosure_eq : closure C0 = C0 := by
    exact Set.Subset.antisymm hsubset subset_closure
  have hclosed : IsClosed C0 := (closure_eq_iff_isClosed).1 hclosure_eq
  have hsumK : (∑ i, Set.rayRecessionCone ℝ (C i)) = K :=
    Set.sum_recessionCones_eq_of_common C K hK ⟨⟨0, hm⟩⟩
  have hrec' : Set.rayRecessionCone ℝ C0 = K := by
    have hrec0 : Set.rayRecessionCone ℝ (closure C0) = K := by
      simpa [hsumK] using hrec
    simpa [hclosed.closure_eq] using hrec0
  exact ⟨hclosed, hrec'⟩

end EuclideanSpace
