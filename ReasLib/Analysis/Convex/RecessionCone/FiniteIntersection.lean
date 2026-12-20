/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionCone.Bounded
public import ReasLib.Analysis.Convex.RecessionCone.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum

/-!
# Recession cones of finite intersections

The recession cone of a finite intersection of closed convex sets with a
common point is the intersection of their recession cones. In finite
dimension, a family of nonempty closed convex sets with the finite
intersection property has no common nonzero recession direction exactly
when some finite subfamily has bounded intersection. A bounded member
already suffices.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 8.
-/

@[expose] public section

namespace Set

/-- A finite intersection of closed convex sets with a common point has ray recession
cone equal to the intersection of the individual ray recession cones. -/
theorem rayRecessionCone_finset_iInter
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : I → Set E) (t : Finset I)
    (hClosed : ∀ i ∈ t, IsClosed (C i)) (hConv : ∀ i ∈ t, Convex ℝ (C i))
    (hNonempty : (⋂ i ∈ t, C i).Nonempty) :
    rayRecessionCone ℝ (⋂ i ∈ t, C i) = ⋂ i ∈ t, rayRecessionCone ℝ (C i) := by
  have hInter : (⋂ i : ↑(t : Set I), C i.1) = ⋂ i ∈ t, C i := by
    ext x
    simp
  have hRecInter : (⋂ i : ↑(t : Set I), rayRecessionCone ℝ (C i.1)) =
      ⋂ i ∈ t, rayRecessionCone ℝ (C i) := by
    ext x
    simp
  rw [← hInter, ← hRecInter]
  exact recessionCone_iInter_eq_iInter (fun i : ↑(t : Set I) => C i.1)
    (fun i => hClosed i.1 i.2) (fun i => hConv i.1 i.2) (hInter.symm ▸ hNonempty)

/-- If a family of closed sets in a finite-dimensional real normed space has no
common nonzero ray recession direction, some finite subfamily already has this property.
Compactness of the unit sphere gives the finite subfamily. -/
theorem exists_finset_trivial_rayRecessionCone
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (C : I → Set E)
    (hClosed : ∀ i : I, IsClosed (C i))
    (hNoCommon : (⋂ i : I, Set.rayRecessionCone ℝ (C i)) = ({0} : Set E)) :
    ∃ t : Finset I, (⋂ i ∈ t, Set.rayRecessionCone ℝ (C i)) = ({0} : Set E) := by
  classical
  let sphereOne : Set E := Metric.sphere (0 : E) 1
  have hSphereInterEmpty :
      sphereOne ∩ (⋂ i : I, Set.rayRecessionCone ℝ (C i)) = (∅ : Set E) := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    intro x hx
    rcases hx with ⟨hxSphere, hxInter⟩
    have hxZeroSet : x ∈ ({0} : Set E) := by
      simpa [hNoCommon] using hxInter
    have hx0 : x = 0 := by
      simpa [Set.mem_singleton_iff] using hxZeroSet
    have hNormEq : ‖x‖ = 1 := by
      simpa [sphereOne, Metric.sphere, dist_eq_norm] using hxSphere
    norm_num [hx0] at hNormEq
  have hClosedRec : ∀ i : I, IsClosed (Set.rayRecessionCone ℝ (C i)) := by
    intro i
    exact recessionCone_isClosed_of_closed (C := C i) (hClosed i)
  have hcompact : IsCompact sphereOne := by
    simpa [sphereOne] using (isCompact_sphere (0 : E) (1 : ℝ))
  rcases hcompact.elim_finite_subfamily_closed
      (t := fun i : I => Set.rayRecessionCone ℝ (C i)) hClosedRec
      (Set.disjoint_iff_inter_eq_empty.mpr hSphereInterEmpty) with ⟨u, huDisjoint⟩
  have huEmpty := Set.disjoint_iff_inter_eq_empty.mp huDisjoint
  refine ⟨u, ?_⟩
  apply Set.Subset.antisymm
  · intro d hd
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hnormPos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      have hInvPos : 0 < ‖d‖⁻¹ := inv_pos.mpr hnormPos
      have hNormedMemFinite :
          (‖d‖⁻¹ : ℝ) • d ∈ ⋂ i ∈ u, Set.rayRecessionCone ℝ (C i) := by
        refine Set.mem_iInter₂.mpr ?_
        intro i hi
        have hdi : d ∈ Set.rayRecessionCone ℝ (C i) := (Set.mem_iInter₂.mp hd) i hi
        exact Set.smul_mem_rayRecessionCone hdi hInvPos.le
      have hNormedOnSphere : (‖d‖⁻¹ : ℝ) • d ∈ sphereOne := by
        have hnormNe : ‖d‖ ≠ 0 := ne_of_gt hnormPos
        have hmul : ‖d‖⁻¹ * ‖d‖ = 1 := inv_mul_cancel₀ hnormNe
        have hnormEq : ‖(‖d‖⁻¹ : ℝ) • d‖ = 1 := by
          calc
            ‖(‖d‖⁻¹ : ℝ) • d‖ = ‖(‖d‖⁻¹ : ℝ)‖ * ‖d‖ := by
              simpa using norm_smul (‖d‖⁻¹ : ℝ) d
            _ = ‖d‖⁻¹ * ‖d‖ := by simp
            _ = 1 := hmul
        simpa [sphereOne, Metric.sphere, dist_eq_norm] using hnormEq
      have hNormedMemInter :
          (‖d‖⁻¹ : ℝ) • d ∈ sphereOne ∩ (⋂ i ∈ u, Set.rayRecessionCone ℝ (C i)) :=
        ⟨hNormedOnSphere, hNormedMemFinite⟩
      simp [huEmpty] at hNormedMemInter
  · intro d hd
    have hd0 : d = 0 := by
      simpa [Set.mem_singleton_iff] using hd
    subst hd0
    refine Set.mem_iInter₂.mpr ?_
    intro i hi
    exact Set.zero_mem_rayRecessionCone

/-- A family has no common recession direction when the intersection of its ray
recession cones consists of zero alone. -/
def HasNoCommonRecessionDirection {E I : Type*} [AddCommGroup E] [Module ℝ E]
    (C : I → Set E) : Prop :=
  (⋂ i, rayRecessionCone ℝ (C i)) = {0}

/-- A family has a bounded finite subintersection when some finite subfamily has
nonempty bounded intersection. -/
def ExistsBoundedFiniteSubintersection {E I : Type*} [Bornology E] (C : I → Set E) : Prop :=
  ∃ t : Finset I, (⋂ i ∈ t, C i).Nonempty ∧ Bornology.IsBounded (⋂ i ∈ t, C i)

/-- A family of nonempty closed convex sets in a finite-dimensional real normed space
with the finite intersection property has no common nonzero ray recession direction
exactly when some finite subfamily has bounded intersection. In particular, a bounded
member suffices to exclude common nonzero recession directions. -/
theorem noCommonRecession_iff_bounded_finset_iInter
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : I → Set E) (hClosed : ∀ i, IsClosed (C i)) (hConv : ∀ i, Convex ℝ (C i))
    (hNonemptyAll : ∀ i, (C i).Nonempty)
    (hFiniteInterNonempty : ∀ t : Finset I, (⋂ i ∈ t, C i).Nonempty) :
    (HasNoCommonRecessionDirection C ↔ ExistsBoundedFiniteSubintersection C) ∧
    ((∃ i : I, Bornology.IsBounded (C i)) → HasNoCommonRecessionDirection C) := by
  classical
  have hFiniteBounded (t : Finset I) (hne : (⋂ i ∈ t, C i).Nonempty) :
      Bornology.IsBounded (⋂ i ∈ t, C i) ↔ (⋂ i ∈ t, rayRecessionCone ℝ (C i)) = {0} := by
    have hClosedInter : IsClosed (⋂ i ∈ t, C i) :=
      isClosed_iInter (fun i => isClosed_iInter (fun _ => hClosed i))
    have hConvInter : Convex ℝ (⋂ i ∈ t, C i) :=
      convex_iInter₂ (fun i _ => hConv i)
    rw [isBounded_iff_rayRecessionCone_eq_singleton_zero hne hClosedInter hConvInter,
      rayRecessionCone_finset_iInter C t (fun i _ => hClosed i) (fun i _ => hConv i) hne]
  have hExistsToNoCommon :
      ExistsBoundedFiniteSubintersection C → HasNoCommonRecessionDirection C := by
    rintro ⟨t, hne, hbounded⟩
    have hTrivial := (hFiniteBounded t hne).mp hbounded
    apply Subset.antisymm
    · intro d hd
      rw [← hTrivial]
      exact mem_iInter₂.mpr (fun i _ => mem_iInter.mp hd i)
    · exact singleton_subset_iff.mpr (mem_iInter.mpr (fun _ => zero_mem_rayRecessionCone))
  refine ⟨⟨?_, hExistsToNoCommon⟩, ?_⟩
  · intro hNoCommon
    obtain ⟨t, ht⟩ := exists_finset_trivial_rayRecessionCone C hClosed hNoCommon
    exact ⟨t, hFiniteInterNonempty t, (hFiniteBounded t (hFiniteInterNonempty t)).mpr ht⟩
  · rintro ⟨i, hi⟩
    apply hExistsToNoCommon
    refine ⟨{i}, ?_, ?_⟩
    · simpa using hNonemptyAll i
    · simpa using hi

end Set
