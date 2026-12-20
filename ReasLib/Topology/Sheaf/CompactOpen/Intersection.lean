/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Category.TopCat.Subset
public import ReasLib.Topology.CompactOpen.Intersection
public import ReasLib.Topology.Sheaves.InverseLimit.PullbackSections

/-!
# Sections over directed intersections of compact opens

This module constructs the canonical comparison from the filtered colimit of sections on a
downward-directed family of compact opens to sections on its intersection.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe w

namespace TopCat.Sheaf.CompactOpen.Intersection

variable {C : Type (w + 1)} [Category.{w} C]
variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ P Q, FunLike (FC P Q) (CC P) (CC Q)] [ConcreteCategory.{w} C FC]
variable [HasColimits C] [HasLimits C]
variable [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]
variable {X : TopCat.{w}}

/-- Sections over the top open after restricting `F` to the subspace carried by `W`. -/
abbrev target (W : Set X) (F : X.Sheaf C) : C :=
  ((TopCat.Sheaf.pullback C (TopCat.subsetInclusion W)).obj F).presheaf.obj
    (op (⊤ : Opens (TopCat.subsetSpace W)))

/-- The inverse image in the intersection subspace of every displayed compact open is the top
open. -/
theorem preimage_eq_top {W : Set X} {S : Set (CompactOpens X)}
    (h : IsCompactOpenDirectedIntersection W S) (U : S) :
    (Opens.map (TopCat.subsetInclusion W)).obj U.1.toOpens =
      (⊤ : Opens (TopCat.subsetSpace W)) :=
  Opens.ext (Set.eq_univ_of_forall fun x ↦
    Set.mem_iInter.mp
      (Set.mem_iInter.mp
        (Eq.mp (congrArg (fun T : Set X ↦ x.1 ∈ T) h.eq_iInter) x.property) U.1)
      U.property)

/-- Transport sections over the inverse image of a displayed compact open to sections over the
top open of the intersection subspace. -/
noncomputable def preimageTopIso {W : Set X} {S : Set (CompactOpens X)}
    (h : IsCompactOpenDirectedIntersection W S) (F : X.Sheaf C) (U : S) :
    ((TopCat.Sheaf.pullback C (TopCat.subsetInclusion W)).obj F).presheaf.obj
        (op ((Opens.map (TopCat.subsetInclusion W)).obj U.1.toOpens)) ≅
      target W F :=
  eqToIso (congrArg
    (fun V ↦ ((TopCat.Sheaf.pullback C
      (TopCat.subsetInclusion W)).obj F).presheaf.obj (op V))
    (preimage_eq_top h U))

end TopCat.Sheaf.CompactOpen.Intersection
