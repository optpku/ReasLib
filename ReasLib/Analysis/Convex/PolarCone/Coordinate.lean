/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Constructions
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import ReasLib.Algebra.Order.OrderedField
import ReasLib.Analysis.Convex.InnerPolarCone.Bipolar
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace

/-!
# Negative coordinate polars of sums and intersections

A vector belongs to the negative coordinate polar when its dot product
with every point of the set is nonpositive. For a finite family of
nonempty convex cones, the negative polar of the Minkowski sum equals
the intersection of their negative polars.

The double negative polar of a nonempty convex cone recovers its closure.
Consequently, the negative polar of the intersection of the closures
of finitely many nonempty convex cones is the closure of the sum of
their negative polars.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

open scoped BigOperators InnerProductSpace Matrix Pointwise

namespace PointedCone

/-- Membership in the dual for the negative dot product means that all pairings
with the input set are nonpositive. -/
theorem mem_negDotProduct_dual_iff {ι : Type*} [Fintype ι] {C : Set (ι → ℝ)} {p : ι → ℝ} :
    p ∈ dual (-dotProductBilin ℝ ℝ) C ↔ ∀ x ∈ C, dotProduct x p ≤ 0 := by
  rw [mem_dual]
  simp only [LinearMap.neg_apply, dotProductBilin_apply_apply, neg_nonneg]

/-- The intersection of the negative coordinate polars of a finite family of sets
is contained in the negative polar of the Minkowski sum. -/
theorem iInter_negDotProductDual_subset_dual_sum {n m : ℕ} (C : Fin m → Set (Fin n → ℝ)) :
    (⋂ i, (dual (-dotProductBilin ℝ ℝ) (C i) : Set (Fin n → ℝ))) ⊆
      (dual (-dotProductBilin ℝ ℝ) (∑ i, C i) : Set (Fin n → ℝ)) := by
  classical
  intro p hp
  apply mem_negDotProduct_dual_iff.mpr
  intro x hx
  obtain ⟨g, hg, rfl⟩ := (Set.mem_fintype_sum _ _).mp hx
  rw [sum_dotProduct]
  exact Finset.sum_nonpos fun i _ =>
    mem_negDotProduct_dual_iff.mp (Set.mem_iInter.mp hp i) (g i) (hg i)

/-- The negative coordinate polar of a finite Minkowski sum of nonempty convex cones
is contained in the intersection of their negative polars. -/
theorem negDotProductDual_sum_subset_iInter {n m : ℕ}
    (K : Fin m → ConvexCone ℝ (Fin n → ℝ))
    (hKne : ∀ i, (K i : Set (Fin n → ℝ)).Nonempty) :
    (dual (-dotProductBilin ℝ ℝ) (∑ i, (K i : Set (Fin n → ℝ))) : Set (Fin n → ℝ)) ⊆
      ⋂ i, (dual (-dotProductBilin ℝ ℝ) (K i : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
  classical
  intro xStar hxStar
  refine Set.mem_iInter.2 ?_
  intro i
  refine mem_negDotProduct_dual_iff.mpr ?_
  intro x hx
  choose y hy using hKne
  let b : ℝ := ∑ j ∈ (Finset.univ.erase i), dotProduct (y j) xStar
  have hmain : ∀ t : ℝ, 0 < t → dotProduct x xStar + t * b ≤ 0 := by
    intro t ht
    let g : Fin m → Fin n → ℝ := fun j => if j = i then x else t • y j
    have hg : ∀ j, g j ∈ (K j : Set (Fin n → ℝ)) := by
      intro j
      by_cases hji : j = i
      · subst hji
        simpa [g] using hx
      · have : t • y j ∈ (K j : Set (Fin n → ℝ)) := (K j).smul_mem ht (hy j)
        simpa [g, hji] using this
    have hsum_mem : (∑ j, g j) ∈ ∑ j, (K j : Set (Fin n → ℝ)) := by
      refine (Set.mem_fintype_sum (f := fun j => (K j : Set (Fin n → ℝ))) (a := ∑ j, g j)).2 ?_
      refine ⟨g, ?_, rfl⟩
      intro j
      exact hg j
    have hle := mem_negDotProduct_dual_iff.mp hxStar (∑ j, g j) hsum_mem
    have hdot : dotProduct (∑ j, g j) xStar = ∑ j, dotProduct (g j) xStar := by
      simpa using (sum_dotProduct (s := Finset.univ) (u := g) (v := xStar))
    have hsum_erase :
        ∑ j ∈ Finset.univ.erase i, dotProduct (g j) xStar = t * b := by
      have hsum_erase' :
          ∑ j ∈ Finset.univ.erase i, dotProduct (g j) xStar =
            ∑ j ∈ Finset.univ.erase i, t * dotProduct (y j) xStar := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [g, hji, smul_dotProduct, smul_eq_mul]
      have hsum_erase'' :
          ∑ j ∈ Finset.univ.erase i, t * dotProduct (y j) xStar =
            t * ∑ j ∈ Finset.univ.erase i, dotProduct (y j) xStar := by
        symm
        simpa using
          (Finset.mul_sum (s := Finset.univ.erase i)
            (f := fun j => dotProduct (y j) xStar) (a := t))
      have hsum_erase''' :
          ∑ j ∈ Finset.univ.erase i, dotProduct (g j) xStar =
            t * ∑ j ∈ Finset.univ.erase i, dotProduct (y j) xStar := by
        exact hsum_erase'.trans hsum_erase''
      simpa [b] using hsum_erase'''
    have hsum :
        ∑ j, dotProduct (g j) xStar = dotProduct x xStar + t * b := by
      have hsplit :
          ∑ j, dotProduct (g j) xStar =
            dotProduct (g i) xStar + ∑ j ∈ Finset.univ.erase i, dotProduct (g j) xStar := by
        exact
          (Finset.add_sum_erase (s := Finset.univ)
            (f := fun j => dotProduct (g j) xStar) (Finset.mem_univ i)).symm
      calc
        ∑ j, dotProduct (g j) xStar
            = dotProduct (g i) xStar + ∑ j ∈ Finset.univ.erase i, dotProduct (g j) xStar := hsplit
        _ = dotProduct x xStar + ∑ j ∈ Finset.univ.erase i, dotProduct (g j) xStar := by
            simp [g]
        _ = dotProduct x xStar + t * b := by
            simp [hsum_erase]
    have hle' : ∑ j, dotProduct (g j) xStar ≤ 0 := by
      simpa [hdot] using hle
    have hle'' : dotProduct x xStar + t * b ≤ 0 := by
      simpa [hsum] using hle'
    exact hle''
  exact le_zero_of_forall_pos_add_mul_le_zero hmain

/-- The negative coordinate polar of a finite Minkowski sum of nonempty convex cones
is the intersection of their negative polars. -/
theorem negDotProductDual_sum_eq_iInter {n m : ℕ}
    (K : Fin m → ConvexCone ℝ (Fin n → ℝ))
    (hKne : ∀ i, (K i : Set (Fin n → ℝ)).Nonempty) :
    (dual (-dotProductBilin ℝ ℝ) (∑ i, (K i : Set (Fin n → ℝ))) : Set (Fin n → ℝ)) =
      ⋂ i, (dual (-dotProductBilin ℝ ℝ) (K i : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
  (negDotProductDual_sum_subset_iInter K hKne).antisymm
    (iInter_negDotProductDual_subset_dual_sum fun i => (K i : Set (Fin n → ℝ)))

private theorem preimage_negDotProduct_dual {n : ℕ} (C : Set (Fin n → ℝ)) :
    EuclideanSpace.equiv (Fin n) ℝ ⁻¹'
        (dual (-dotProductBilin ℝ ℝ) C : Set (Fin n → ℝ)) =
      Set.polarCone (EuclideanSpace.equiv (Fin n) ℝ ⁻¹' C) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hinner (u v : EuclideanSpace ℝ (Fin n)) : ⟪u, v⟫_ℝ = dotProduct (e u) (e v) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply, e] using
      EuclideanSpace.inner_toEuclidean_eq_dotProduct (e u) (e v)
  ext p
  change e p ∈ dual (-dotProductBilin ℝ ℝ) C ↔ p ∈ Set.polarCone (e ⁻¹' C)
  rw [mem_negDotProduct_dual_iff, Set.mem_polarCone_iff_forall_inner_nonpos]
  constructor
  · intro h u hu
    rw [hinner]
    exact h (e u) hu
  · intro h x hx
    have hx' : e.symm x ∈ e ⁻¹' C := by
      simpa only [Set.mem_preimage, e.apply_symm_apply] using hx
    simpa only [hinner, e.apply_symm_apply] using h (e.symm x) hx'

/-- The double negative coordinate polar of a nonempty convex cone is its closure. -/
theorem negDotProductDual_dual_eq_closure {n : ℕ}
    (K : ConvexCone ℝ (Fin n → ℝ)) (hKne : (K : Set (Fin n → ℝ)).Nonempty) :
    (dual (-dotProductBilin ℝ ℝ)
      (dual (-dotProductBilin ℝ ℝ) (K : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) :
        Set (Fin n → ℝ)) = closure (K : Set (Fin n → ℝ)) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let K' := K.comap e.toLinearMap
  have hK' : (K' : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
    obtain ⟨x, hx⟩ := hKne
    exact ⟨e.symm x, by simpa [K', ConvexCone.coe_comap] using hx⟩
  apply Set.preimage_injective.mpr e.surjective
  rw [preimage_negDotProduct_dual, preimage_negDotProduct_dual, e.preimage_closure]
  exact K'.polarCone_polarCone_eq_closure hK'

/-- The negative polar of a finite sum of negative polars of nonempty convex cones
is the intersection of the closures of the input cones. -/
theorem negDotProductDual_sum_duals_eq_iInter_closure {n m : ℕ}
    (K : Fin m → ConvexCone ℝ (Fin n → ℝ))
    (hKne : ∀ i, (K i : Set (Fin n → ℝ)).Nonempty) :
    (dual (-dotProductBilin ℝ ℝ)
      (∑ i, (dual (-dotProductBilin ℝ ℝ) (K i : Set (Fin n → ℝ)) : Set (Fin n → ℝ))) :
        Set (Fin n → ℝ)) = ⋂ i, closure (K i : Set (Fin n → ℝ)) := by
  let D (i : Fin m) := dual (-dotProductBilin ℝ ℝ) (K i : Set (Fin n → ℝ))
  have h := negDotProductDual_sum_eq_iInter (fun i => (D i).toConvexCone)
    (fun i => ⟨0, (D i).zero_mem⟩)
  change (dual (-dotProductBilin ℝ ℝ) (∑ i, (D i : Set (Fin n → ℝ))) :
    Set (Fin n → ℝ)) = ⋂ i, closure (K i : Set (Fin n → ℝ))
  exact h.trans (congrArg (fun f : Fin m → Set (Fin n → ℝ) ↦ ⋂ i, f i)
    (funext fun i ↦ negDotProductDual_dual_eq_closure (K i) (hKne i)))

/-- The double negative polar of a finite sum of negative polars is the closure of that sum. -/
theorem negDotProductDual_dual_sum_eq_closure {n m : ℕ}
    (K : Fin m → ConvexCone ℝ (Fin n → ℝ)) :
    (dual (-dotProductBilin ℝ ℝ)
      (dual (-dotProductBilin ℝ ℝ)
        (∑ i, (dual (-dotProductBilin ℝ ℝ) (K i : Set (Fin n → ℝ)) : Set (Fin n → ℝ))) :
          Set (Fin n → ℝ)) : Set (Fin n → ℝ)) =
      closure (∑ i, (dual (-dotProductBilin ℝ ℝ) (K i : Set (Fin n → ℝ)) : Set (Fin n → ℝ))) := by
  classical
  let D (i : Fin m) := dual (-dotProductBilin ℝ ℝ) (K i : Set (Fin n → ℝ))
  let Ksum : ConvexCone ℝ (Fin n → ℝ) :=
    { carrier := ∑ i, (D i : Set (Fin n → ℝ))
      smul_mem' := by
        intro c hc x hx
        obtain ⟨g, hg, rfl⟩ := (Set.mem_fintype_sum _ _).mp hx
        exact (Set.mem_fintype_sum _ _).mpr
          ⟨fun i => c • g i, fun i => (D i).toConvexCone.smul_mem hc (hg i),
            (Finset.smul_sum (s := Finset.univ) (f := g) (r := c)).symm⟩
      add_mem' := by
        intro x hx y hy
        obtain ⟨g, hg, rfl⟩ := (Set.mem_fintype_sum _ _).mp hx
        obtain ⟨f, hf, rfl⟩ := (Set.mem_fintype_sum _ _).mp hy
        exact (Set.mem_fintype_sum _ _).mpr
          ⟨fun i => g i + f i, fun i => (D i).add_mem (hg i) (hf i), Finset.sum_add_distrib⟩ }
  exact negDotProductDual_dual_eq_closure Ksum
    ⟨0, (Set.mem_fintype_sum _ _).mpr ⟨fun _ => 0, fun i => (D i).zero_mem, by simp⟩⟩

/-- The negative polar of the intersection of the closures of finitely many nonempty
convex cones is the closure of the Minkowski sum of their negative polars. -/
theorem negDotProductDual_iInter_closure_eq_closure_sum {n m : ℕ}
    (K : Fin m → ConvexCone ℝ (Fin n → ℝ))
    (hKne : ∀ i, (K i : Set (Fin n → ℝ)).Nonempty) :
    (dual (-dotProductBilin ℝ ℝ) (⋂ i, closure (K i : Set (Fin n → ℝ))) : Set (Fin n → ℝ)) =
      closure (∑ i, (dual (-dotProductBilin ℝ ℝ) (K i : Set (Fin n → ℝ)) : Set (Fin n → ℝ))) := by
  rw [← negDotProductDual_sum_duals_eq_iInter_closure K hKne]
  exact negDotProductDual_dual_sum_eq_closure K

end PointedCone
