/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Covering.Universal
public import ReasLib.Topology.Covering.Regular
public import ReasLib.Topology.Covering.Morphism

/-!
# Morphisms from universal covers

The fundamental group of a simply connected total space has trivial image in the fundamental
group of the base. This makes every universal covering regular at each choice of point.

Given points over the same basepoint, a universal cover with locally path-connected total
space admits a unique morphism to a path-connected covering carrying the chosen point to the
chosen point. If both covers are universal and have locally path-connected total spaces,
there is a unique isomorphism carrying one chosen point to the other.

## References

* J. P. May, *A Concise Course in Algebraic Topology* (1999), Chapter 3.
-/

public section

open CategoryTheory
open scoped FundamentalGroup

universe u

namespace IsUniversalCoveringMap

variable {E E' B : Type u}
  [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  {p : C(E, B)} {p' : C(E', B)}

/-- A universal covering has trivial image in the fundamental group of the base at every
chosen fiber point, since its total space is simply connected. -/
theorem mapOfEq_range_eq_bot
    (hp : IsUniversalCoveringMap p) (b : B) (e : p ⁻¹' {b}) :
    (FundamentalGroup.mapOfEq p e.2).range = ⊥ := by
  rw [MonoidHom.range_eq_bot_iff]
  apply MonoidHom.ext
  intro γ
  have hγ : γ = 1 := by
    -- Local instance justification (proof-local temporary data): the fundamental group is subsingleton by simple connectedness supplied by the explicit covering proof.
    letI : SimplyConnectedSpace E := hp.simplyConnectedSpace
    exact Subsingleton.elim γ 1
  rw [hγ, map_one, MonoidHom.one_apply]

/-- For a universal covering, the image subgroup `p_*(π₁(E, e))` is trivial,
since the total space is simply connected. -/
theorem fundamentalGroup_map_range_eq_bot (hp : IsUniversalCoveringMap p) (e : E) :
    (FundamentalGroup.map p e).range = ⊥ := by
  rw [FundamentalGroup.mapOfEq_rfl e]
  exact hp.mapOfEq_range_eq_bot (p e) ⟨e, rfl⟩

/-- A universal covering map is regular at every chosen basepoint because the trivial
image of the fundamental group of the total space is normal. -/
theorem isRegularCoveringMap (hp : IsUniversalCoveringMap p) (e : E) :
    IsRegularCoveringMap p e :=
  ⟨hp.isPathConnectedCoveringMap, hp.fundamentalGroup_map_range_eq_bot e ▸ Subgroup.normal_bot⟩

variable [LocallyPathConnectedSpace E]

/-- From a universal covering with locally path-connected total space to a path-connected
covering over the same base, there is a unique morphism sending a chosen point to a chosen
point over the same basepoint. The trivial source image gives the required subgroup inclusion. -/
theorem existsUnique_pointPreservingHom
    (hp : IsUniversalCoveringMap p) (hp' : IsPathConnectedCoveringMap p')
    (b : B) (e : p ⁻¹' {b}) (e' : p' ⁻¹' {b}) :
    ∃! h : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p'), h.left.hom e.1 = e'.1 := by
  -- Local instance justification (proof-local temporary data): the subgroup-inclusion criterion needs path connectedness derived from the explicit universal covering proof.
  letI : SimplyConnectedSpace E := hp.simplyConnectedSpace
  apply (IsPathConnectedCoveringMap.existsUnique_coveringSpaceMorphism_iff_fundamentalGroup_range_le
    hp.isPathConnectedCoveringMap hp' b e e').2
  rw [mapOfEq_range_eq_bot hp b e]
  exact bot_le

/-- Between two universal coverings with locally path-connected total spaces over the same base,
there is a unique isomorphism sending a chosen point to a chosen point over the same basepoint.
The two fundamental-group images are trivial, so the unique pointed morphism is invertible. -/
theorem existsUnique_pointPreservingIso
    [LocallyPathConnectedSpace E']
    (hp : IsUniversalCoveringMap p) (hp' : IsUniversalCoveringMap p')
    (b : B) (e : p ⁻¹' {b}) (e' : p' ⁻¹' {b}) :
    ∃! i : Over.mk (TopCat.ofHom p) ≅ Over.mk (TopCat.ofHom p'),
      i.hom.left.hom e.1 = e'.1 := by
  obtain ⟨h, hh, huniq⟩ :=
    hp.existsUnique_pointPreservingHom hp'.isPathConnectedCoveringMap b e e'
  have hIso : IsIso h := by
    -- Local instance justification (proof-local temporary data): the subgroup-equality criterion needs path connectedness of the source from its universal covering proof.
    letI : SimplyConnectedSpace E := hp.simplyConnectedSpace
    -- Local instance justification (proof-local temporary data): the subgroup-equality criterion needs path connectedness of the target from its universal covering proof.
    letI : SimplyConnectedSpace E' := hp'.simplyConnectedSpace
    apply (IsPathConnectedCoveringMap.coveringSpaceMorphism_isIso_iff_fundamentalGroup_range_eq
      hp.isPathConnectedCoveringMap hp'.isPathConnectedCoveringMap b e e' h hh).2
    rw [mapOfEq_range_eq_bot hp b e, mapOfEq_range_eq_bot hp' b e']
  refine ⟨@asIso _ _ _ _ h hIso, ?_, ?_⟩
  · exact hh
  · intro i hi
    exact Iso.ext (huniq i.hom hi)

end IsUniversalCoveringMap
