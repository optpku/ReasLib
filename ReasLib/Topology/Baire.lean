/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Countable intersections and unions in Baire spaces

In a complete metric space, a countable intersection of dense open sets is
dense and is a `Gδ` set.

In a Baire space, for a sequence of open sets, taking the interior of the
closure of their intersection gives the same set as taking the interior of
the intersection of their closures. By taking complements, for a sequence
of closed sets the closure of the union of their interiors equals the
closure of the interior of their union.
-/

public section

universe u

open Set

/-- In a complete metric space, the intersection of a sequence of dense open sets
is dense and is a `Gδ` set. -/
theorem Metric.dense_isGδ_iInter_of_isOpen {X : Type u} [MetricSpace X] [CompleteSpace X]
    (C : ℕ → Set X) (h_open : ∀ n, IsOpen (C n)) (h_dense : ∀ n, Dense (C n)) :
    Dense (⋂ n, C n) ∧ IsGδ (⋂ n, C n) :=
  ⟨dense_iInter_of_isOpen h_open h_dense, IsGδ.iInter_of_isOpen h_open⟩

variable {X : Type u} [TopologicalSpace X] [BaireSpace X]

/-- For a countable family of open sets in a Baire space, the interior of the closure of their
intersection equals the interior of the intersection of their closures. -/
theorem interior_closure_iInter_eq_interior_iInter_closure_of_isOpen
    (U : ℕ → Set X) (hopen : ∀ n, IsOpen (U n)) :
    interior (closure (⋂ n, U n)) = interior (⋂ n, closure (U n)) := by
  let s : Set X := interior (⋂ n, closure (U n))
  have hs_open : IsOpen s := isOpen_interior
  have hs_subset_closure : ∀ n, s ⊆ closure (U n) := fun n ↦
    interior_subset.trans <| iInter_subset _ n
  have hdense : ∀ n, Dense (((↑) : s → X) ⁻¹' U n) := fun n ↦ by
    rw [dense_iff_closure_eq]
    apply eq_univ_iff_forall.2
    intro x
    rw [← hs_open.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage
      continuous_subtype_val]
    exact hs_subset_closure n x.2
  have hpreimage_dense :
      Dense (⋂ n, (((↑) : s → X) ⁻¹' U n)) :=
    @BaireSpace.baire_property s _ hs_open.baireSpace
      (fun n ↦ (((↑) : s → X) ⁻¹' U n))
      (fun n ↦ (hopen n).preimage continuous_subtype_val) hdense
  have hs_subset : s ⊆ closure (⋂ n, U n) := by
    intro x hx
    have hx' : x ∈ closure (((↑) : s → X) '' (⋂ n, (((↑) : s → X) ⁻¹' U n))) :=
      (Subtype.dense_iff.mp hpreimage_dense) hx
    exact (closure_mono (by
      rintro y ⟨y, hy, rfl⟩
      have hy' : ∀ n, (y : X) ∈ U n := by
        simpa [Set.mem_iInter] using hy
      exact mem_iInter.2 hy') hx')
  refine Subset.antisymm ?_ (interior_maximal hs_subset hs_open)
  exact interior_mono <|
    closure_minimal (iInter_mono fun n ↦ subset_closure) <|
      isClosed_iInter fun _ ↦ isClosed_closure

/-- For a countable family of closed sets in a Baire space, the closure of the union of their
interiors equals the closure of the interior of their union. -/
theorem closure_iUnion_interior_eq_closure_interior_iUnion_of_isClosed
    (C : ℕ → Set X) (hclosed : ∀ n, IsClosed (C n)) :
    closure (⋃ n, interior (C n)) = closure (interior (⋃ n, C n)) := by
  let U : ℕ → Set X := fun n ↦ (C n)ᶜ
  have hU :
      interior (closure (⋂ n, U n)) = interior (⋂ n, closure (U n)) :=
    interior_closure_iInter_eq_interior_iInter_closure_of_isOpen U
      (fun n ↦ (hclosed n).isOpen_compl)
  have hU' := congrArg Compl.compl hU
  rw [← closure_compl, ← closure_compl] at hU'
  simpa [U, compl_iInter, compl_iUnion, ← interior_compl] using hU'.symm
