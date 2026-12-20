/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Analysis.Convex.RecessionCone.Basic
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.Projection
import ReasLib.Analysis.Convex.MatrixPolyhedron.LinearImage
import ReasLib.Analysis.Convex.Polyhedral.CoordinateOperations
import ReasLib.Analysis.Convex.Polyhedral.MatrixPresentation
import ReasLib.Analysis.Convex.RecessionCone.Bounded

/-!
# Helly's theorem with recession hypotheses

A possibly infinite family of nonempty closed convex sets in real
coordinate space of dimension n has a common point if every selection
of at most n + 1 members intersects and there is no nonzero common
recession direction. A second version uses a finite block of
polyhedral members and assumes every common recession direction is
a lineality direction of each member outside that block.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 21 and 27.
-/

@[expose] public section

open scoped Pointwise

namespace ReasLib.Analysis.Convex

/-- Some finite block of the family consists of polyhedra, and every common recession
direction is a lineality direction of each member outside that block. -/
def HasFinitePolyhedralRecessionControl {n : ℕ} {I : Type*}
    (C : I → Set (Fin n → ℝ)) : Prop :=
  ∃ I₀ : Finset I,
    (∀ i ∈ I₀, IsPolyhedralConvexSet n (C i)) ∧
    ∀ d, (∀ i, d ∈ Set.rayRecessionCone ℝ (C i)) →
      ∀ i ∉ I₀, d ∈ (-Set.rayRecessionCone ℝ (C i)) ∩ Set.rayRecessionCone ℝ (C i)

private theorem nonempty_iInter_of_finite_intersections_of_zero_recession
    {n : ℕ} {I : Type*} (D : I → Set (Fin n → ℝ))
    (hc : ∀ i, IsClosed (D i)) (hv : ∀ i, Convex ℝ (D i))
    (hfin : ∀ s : Finset I, (⋂ i ∈ s, D i).Nonempty)
    (hzero : ∀ y, (∀ i, y ∈ Set.rayRecessionCone ℝ (D i)) → y = 0) :
    (⋂ i, D i).Nonempty := by
  classical
  let R := fun i => Set.rayRecessionCone ℝ (D i)
  have hdisj : (Metric.sphere (0 : Fin n → ℝ) 1 ∩ ⋂ i, R i) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hy, hR⟩
    have hy0 := hzero y (Set.mem_iInter.mp hR)
    simp [hy0] at hy
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).elim_finite_subfamily_closed
    R (fun i => recessionCone_isClosed_of_closed (hc i)) (Set.disjoint_iff_inter_eq_empty.mpr hdisj)
  let K := ⋂ i ∈ s, D i
  have hKclosed : IsClosed K := isClosed_iInter fun i => isClosed_iInter fun _ => hc i
  have hKconv : Convex ℝ K := convex_iInter fun i => convex_iInter fun _ => hv i
  have hKbdd : Bornology.IsBounded K := by
    by_contra h
    obtain ⟨y, hy0, hy⟩ :=
      exists_nonzero_mem_recessionCone_of_unbounded (hfin s) hKclosed hKconv h
    have heq : K = ⋂ i : {i // i ∈ s}, D i := by
      ext x
      simp [K]
    have hy' : ∀ i ∈ s, y ∈ R i := by
      change y ∈ Set.rayRecessionCone ℝ K at hy
      have hne : (⋂ i : {i // i ∈ s}, D i).Nonempty := heq ▸ hfin s
      rw [heq, recessionCone_iInter_eq_iInter (fun i : {i // i ∈ s} => D i)
        (fun i => hc i) (fun i => hv i) hne] at hy
      exact fun i hi => Set.mem_iInter.mp hy ⟨i, hi⟩
    have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hz : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : Fin n → ℝ) 1 ∩ ⋂ i ∈ s, R i := by
      refine ⟨?_, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_⟩
      · simp [norm_smul, hnorm.ne']
      · exact Set.smul_mem_rayRecessionCone (hy' i hi) (inv_nonneg.mpr hnorm.le)
    exact Set.disjoint_left.mp hs hz.1 hz.2
  obtain ⟨x, hx⟩ := (Metric.isCompact_of_isClosed_isBounded hKclosed hKbdd).inter_iInter_nonempty
    D hc (fun u => by
      obtain ⟨x, hx⟩ := hfin (s ∪ u)
      have hm := fun i hi => Set.mem_iInter.mp (Set.mem_iInter.mp hx i) hi
      refine ⟨x, ?_, ?_⟩
      · exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi =>
          hm i (Finset.mem_union_left u hi)
      · exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi =>
          hm i (Finset.mem_union_right s hi))
  exact ⟨x, hx.2⟩

/-- A family of nonempty closed convex sets in real coordinate space has a common point
if all subfamilies of at most `n + 1` members intersect and a finite polyhedral block
controls the common recession directions. -/
theorem helly_of_finitePolyhedralRecessionControl {n : ℕ} {I : Type*}
    (C : I → Set (Fin n → ℝ))
    (_hCnonempty : ∀ i, (C i).Nonempty)
    (hCclosed : ∀ i, IsClosed (C i))
    (hCconvex : ∀ i, Convex ℝ (C i))
    (hWeakerRecession : HasFinitePolyhedralRecessionControl C)
    (hFiniteIntersectionNonempty :
      ∀ s : Finset I, s.card ≤ n + 1 → ∃ x, ∀ i ∈ s, x ∈ C i) :
    ∃ x, ∀ i, x ∈ C i := by
  classical
  obtain ⟨I₀, hpoly, hcontrol⟩ := hWeakerRecession
  have hfin (s : Finset I) : (⋂ i ∈ s, C i).Nonempty := by
    apply Convex.helly_theorem' (fun i _ => hCconvex i)
    intro t _ ht
    obtain ⟨x, hx⟩ := hFiniteIntersectionNonempty t (by simpa using ht)
    exact ⟨x, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr (hx i)⟩
  let P := ⋂ i ∈ I₀, C i
  have hPpoly : IsPolyhedralConvexSet n P := by
    have hblock (s : Finset I) (hs : s ⊆ I₀) : IsPolyhedralConvexSet n (⋂ i ∈ s, C i) := by
      induction s using Finset.induction_on with
      | empty =>
          refine (isPolyhedralConvexSet_iff_exists_finite_halfspaces n _).2
            ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
          simp
      | insert i s hi ih =>
          rw [Finset.set_biInter_insert]
          exact (hpoly i (hs (Finset.mem_insert_self i s))).inter
            (ih (fun j hj => hs (Finset.mem_insert_of_mem hj)))
    exact hblock I₀ Finset.Subset.rfl
  have hPne : P.Nonempty := hfin I₀
  have hPclosed : IsClosed P := isClosed_iInter fun i => isClosed_iInter fun _ => hCclosed i
  have hPconv : Convex ℝ P := convex_iInter fun i => convex_iInter fun _ => hCconvex i
  let J := {i // i ∉ I₀}
  let L := ⨅ i : J, linealitySubmodule ℝ (C i)
  obtain ⟨W, hLW⟩ := L.exists_isCompl
  let π : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := W.projection L hLW.symm
  have hsat (i : J) {x y : Fin n → ℝ} (hx : x ∈ C i) (he : π x = π y) : y ∈ C i := by
    have hd : y - x ∈ L := (Submodule.projection_apply_eq_zero_iff hLW.symm).1 (by
      change π (y - x) = 0
      rw [map_sub, he, sub_self])
    have hline := mem_linealitySubmodule_iff.mp ((Submodule.mem_iInf _).mp hd i)
    have hy := (mem_linealitySpace_iff.mp hline) hx 1
    simpa only [one_smul, add_sub_cancel] using hy
  have hpre (i : J) {x : Fin n → ℝ} : π x ∈ π '' C i ↔ x ∈ C i := by
    constructor
    · rintro ⟨y, hy, he⟩
      exact hsat i hy he
    · exact fun hx => ⟨x, hx, rfl⟩
  have hslice (i : J) : π '' C i = C i ∩ (W : Set (Fin n → ℝ)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hw := Submodule.projection_apply_mem hLW.symm y
      exact ⟨hsat i hy (Submodule.projection_apply_of_mem_left hLW.symm hw).symm, hw⟩
    · rintro ⟨hx, hw⟩
      exact ⟨x, hx, Submodule.projection_apply_of_mem_left hLW.symm hw⟩
  let D : Sum Unit J → Set (Fin n → ℝ) := Sum.elim (fun _ => π '' P) (fun i => π '' C i)
  have hPmatrix := (isPolyhedralConvexSet_iff_is_polyhedron P).mp hPpoly
  have hPiclosed : IsClosed (π '' P) := by
    obtain ⟨k, _, b, β, heq⟩ := (isPolyhedralConvexSet_iff_is_polyhedron _).mpr
      (linearImage_isPolyhedron_of_polyhedron π P hPmatrix)
    rw [heq]
    exact isClosed_iInter fun i => isClosed_le (continuous_id.dotProduct continuous_const) continuous_const
  have hDclosed : ∀ j, IsClosed (D j)
    | .inl _ => hPiclosed
    | .inr i => by
      change IsClosed (π '' C i)
      rw [hslice i]
      exact (hCclosed i).inter W.closed_of_finiteDimensional
  have hDconv : ∀ j, Convex ℝ (D j)
    | .inl _ => hPconv.linear_image π
    | .inr i => (hCconvex i).linear_image π
  have hDfin (s : Finset (Sum Unit J)) : (⋂ j ∈ s, D j).Nonempty := by
    let block : Sum Unit J → Finset I :=
      Sum.elim (fun _ => I₀) (fun i => {i.val})
    obtain ⟨x, hx⟩ := hfin (s.biUnion block)
    have hm (j) (hj : j ∈ s) (i) (hi : i ∈ block j) : x ∈ C i :=
      Set.mem_iInter.mp (Set.mem_iInter.mp hx i) (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)
    refine ⟨π x, Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun hj => ?_⟩
    cases j with
    | inl u => exact ⟨x, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr (hm _ hj i), rfl⟩
    | inr i => exact ⟨x, hm _ hj i (Finset.mem_singleton_self _), rfl⟩
  have hDzero (y) (hy : ∀ j, y ∈ Set.rayRecessionCone ℝ (D j)) : y = 0 := by
    have hyP : y ∈ recessionCone ℝ (π '' P) := hy (.inl ())
    rw [recessionCone_linearImage_eq_image_recessionCone_of_polyhedron π P hPmatrix hPne] at hyP
    obtain ⟨d, hdP, hd⟩ := hyP
    have hdAll (i : I) : d ∈ Set.rayRecessionCone ℝ (C i) := by
      by_cases hi : i ∈ I₀
      · have heq : P = ⋂ j : {i // i ∈ I₀}, C j := by
          ext x
          simp [P]
        change d ∈ Set.rayRecessionCone ℝ P at hdP
        have hne : (⋂ j : {i // i ∈ I₀}, C j).Nonempty := heq ▸ hPne
        rw [heq, recessionCone_iInter_eq_iInter (fun j : {i // i ∈ I₀} => C j)
          (fun j => hCclosed j) (fun j => hCconvex j) hne] at hdP
        exact Set.mem_iInter.mp hdP ⟨i, hi⟩
      · let j : J := ⟨i, hi⟩
        refine Set.mem_rayRecessionCone_iff.mpr fun x hx t ht => (hpre j).mp ?_
        have hj : y ∈ Set.rayRecessionCone ℝ (π '' C j) := hy (.inr j)
        simpa only [map_add, map_smul, hd] using
          (Set.mem_rayRecessionCone_iff.mp hj ((hpre j).mpr hx) t ht)
    have hdL : d ∈ L := (Submodule.mem_iInf _).mpr fun i => by
      rw [mem_linealitySubmodule_iff, linealitySpace_eq_recessionCone_inter_neg, Set.inter_comm]
      exact hcontrol d hdAll i i.property
    exact hd.symm.trans ((Submodule.projection_apply_eq_zero_iff hLW.symm).mpr hdL)
  obtain ⟨y, hy⟩ := nonempty_iInter_of_finite_intersections_of_zero_recession
    D hDclosed hDconv hDfin hDzero
  have hyP : y ∈ π '' P := Set.mem_iInter.mp hy (.inl ())
  obtain ⟨x, hx, hxy⟩ := hyP
  refine ⟨x, fun i => ?_⟩
  by_cases hi : i ∈ I₀
  · exact Set.mem_iInter.mp (Set.mem_iInter.mp hx i) hi
  · have hyi : y ∈ π '' C i := Set.mem_iInter.mp hy (.inr ⟨i, hi⟩)
    exact (hpre ⟨i, hi⟩).mp (hxy ▸ hyi)

/-- A family of nonempty closed convex subsets of real coordinate space with no common
nonzero recession direction has a common point if every subfamily of at most `n + 1`
members has a common point. -/
theorem helly_of_noCommonRecession
    {n : ℕ} {I : Type*}
    (C : I → Set (Fin n → ℝ))
    (hCnonempty : ∀ i : I, (C i).Nonempty)
    (hCclosed : ∀ i : I, IsClosed (C i))
    (hCconvex : ∀ i : I, Convex ℝ (C i))
    (hNoCommonRecession :
      ¬ ∃ d : Fin n → ℝ, d ≠ 0 ∧ ∀ i : I, d ∈ Set.rayRecessionCone ℝ (C i))
    (hFiniteIntersectionNonempty :
      ∀ s : Finset I, s.card ≤ n + 1 → ∃ x : Fin n → ℝ, ∀ i ∈ s, x ∈ C i) :
    ∃ x : Fin n → ℝ, ∀ i : I, x ∈ C i := by
  have hControl : HasFinitePolyhedralRecessionControl C := by
    refine ⟨∅, ?_, ?_⟩
    · simp
    · intro d hd i _
      have hd0 : d = 0 := Classical.byContradiction fun hne =>
        hNoCommonRecession ⟨d, hne, hd⟩
      have hz : (0 : Fin n → ℝ) ∈ Set.rayRecessionCone ℝ (C i) :=
        Set.zero_mem_rayRecessionCone
      subst d
      exact ⟨Set.mem_neg.mpr (by simpa only [neg_zero] using hz), hz⟩
  exact helly_of_finitePolyhedralRecessionControl C hCnonempty hCclosed hCconvex
    hControl hFiniteIntersectionNonempty

end ReasLib.Analysis.Convex
