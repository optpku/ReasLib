module

public import ReasLib.GroupTheory.FreeGroup.Predecessor
public import ReasLib.GroupTheory.FreeGroup.NielsenBasis

import all ReasLib.GroupTheory.FreeGroup.Predecessor
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Algebra.Group.Torsion

universe u

public section

variable {X : Type u} [DecidableEq X]

open FreeGroup

/-- Under a well-order refining free-group norm, predecessor-independent elements
satisfying the Nielsen triple inequality form a free basis. -/
theorem predecessorIndependentSet_isFreeGroupBasis
    (G : Subgroup (FreeGroup X)) (r : G → G → Prop) [IsWellOrder G r]
    (h_length : ∀ ⦃g h : G⦄,
      FreeGroup.norm (g : FreeGroup X) < FreeGroup.norm (h : FreeGroup X) → r g h)
    (h_triple : PredecessorIndependentTripleCondition G r) :
    IsFreeGroupBasis (predecessorIndependentSet G r) := by
  classical
  set U : Set (FreeGroup X) := predecessorIndependentSubset G r with hUdef
  have hU : FreeGroup.IsNReduced U := by
    simpa [hUdef] using predecessorIndependentSet_isNReduced G r h_length h_triple
  have hBasis :
      IsFreeGroupBasis {x : Subgroup.closure U | (x : FreeGroup X) ∈ U} :=
    closure_preimage_isFreeGroupBasis_of_isNReduced U hU (by
      rintro _ ⟨g, hg, rfl⟩ hginv
      have hi : g⁻¹ ∈ predecessorIndependentSet G r :=
        (coe_mem_predecessorIndependentSubset G r g⁻¹).mp hginv
      have hg_ne : g ≠ g⁻¹ := by
        intro he
        have hsq : (g : FreeGroup X) ^ 2 = 1 := by
          calc
            (g : FreeGroup X) ^ 2 = (g : FreeGroup X)⁻¹ * (g : FreeGroup X) := by
              simpa only [pow_two, Subgroup.coe_subtype, Subgroup.coe_inv] using
                congrArg (fun a : FreeGroup X ↦ a * (g : FreeGroup X))
                  (congrArg G.subtype he)
            _ = 1 := inv_mul_cancel _
        have hg1 := (pow_eq_one_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hsq
        exact hU.term_ne_one (show (g : FreeGroup X) ∈ U from ⟨g, hg, rfl⟩) hg1
      rcases (trichotomous_of r g g⁻¹) with h | he | h
      · exact hi ((predecessorGeneratedSubgroup G r g⁻¹).inv_mem (Subgroup.subset_closure h))
      · exact hg_ne he
      · exact hg (by
          simpa only [inv_inv] using
            (predecessorGeneratedSubgroup G r g).inv_mem (Subgroup.subset_closure h)))
  have hU_subset : U ⊆ (G : Set (FreeGroup X)) := by
    intro g hg
    rcases (show g ∈ predecessorIndependentSubset G r from by
      simpa [hUdef] using hg) with ⟨h, hh, rfl⟩
    exact h.2
  have hG_le : G ≤ Subgroup.closure U := by
    intro g hg
    let g' : G := ⟨g, hg⟩
    let P : G → Prop := fun h ↦ (h : FreeGroup X) ∈ Subgroup.closure U
    change P g'
    have hwf : WellFounded r := IsWellFounded.wf
    refine hwf.induction g' ?_
    intro g ih
    by_cases hgA : g ∈ predecessorIndependentSet G r
    · exact Subgroup.subset_closure <| by
        simpa [hUdef] using
          (show (g : FreeGroup X) ∈ predecessorIndependentSubset G r from by simpa using hgA)
    · have hgPred : g ∈ predecessorGeneratedSubgroup G r g := by
        by_contra hgPred
        exact hgA ((mem_predecessorIndependentSet_iff G r g).2 hgPred)
      have hpred_le :
          predecessorGeneratedSubgroup G r g ≤
            Subgroup.comap (G.subtype : G →* FreeGroup X) (Subgroup.closure U) := by
        rw [predecessorGeneratedSubgroup_eq_closure]
        rw [Subgroup.closure_le]
        intro h hh
        exact ih h hh
      exact hpred_le hgPred
  have hclosure_eq : Subgroup.closure U = G := by
    refine le_antisymm ?_ hG_le
    rw [Subgroup.closure_le]
    exact hU_subset
  have hBasis' : @IsFreeGroupBasis G inferInstance {x : G | (x : FreeGroup X) ∈ U} := by
    exact Eq.mp (by rw [hclosure_eq]) hBasis
  have hpreimage_eq : {x : G | (x : FreeGroup X) ∈ U} = predecessorIndependentSet G r := by
    ext g
    rw [hUdef]
    exact coe_mem_predecessorIndependentSubset (G := G) (r := r) g
  change @IsFreeGroupBasis G inferInstance (predecessorIndependentSet G r)
  exact hpreimage_eq ▸ hBasis'

end
