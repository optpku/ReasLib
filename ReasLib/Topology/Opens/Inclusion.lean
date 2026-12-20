/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Sheaves.Functors

/-!
# Open subset inclusions in TopCat

This module owns the canonical topological spaces associated to open subsets of a `TopCat` object,
their inclusion maps, and the fundamental composition/identity simp lemmas.

The API is organized under `TopCat.Opens.Subspace` namespace for dot-notation access.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace Topology
open TopologicalSpace.Opens

noncomputable section

universe w

namespace TopCat.Opens.Subspace

variable {X : TopCat.{w}}

/-- The topological space underlying an open subset `U ⊆ X`. -/
abbrev space (U : Opens X) : TopCat.{w} :=
  (Opens.toTopCat X).obj U

/-- The inclusion of the open subspace `U` into its ambient space. -/
abbrev inclusion (U : Opens X) : space U ⟶ X :=
  Opens.inclusion' U

/-- The inverse image of an ambient open along the inclusion of an open subspace. -/
abbrev preimageOpen (U : Opens X) (V : Opens X) : Opens (space U) :=
  (Opens.map (inclusion U)).obj V

/-- The canonical morphism of open subspaces induced by `W ≤ U` in the lattice of opens. -/
abbrev homOfLE {W U : Opens X} (h : W ≤ U) : space W ⟶ space U :=
  (Opens.toTopCat X).map (CategoryTheory.homOfLE h)

/-- The inverse-image functor on opens induced by an inclusion of open subspaces. -/
abbrev restrictionFunctor {W U : Opens X} (h : W ≤ U) :
    Opens (space U) ⥤ Opens (space W) :=
  Opens.map (homOfLE h)

section Composition

end Composition

section OpenEmbedding

/-- The direct-image functor on opens induced by the inclusion of an open subspace is continuous
for the canonical Grothendieck topologies. -/
instance inclusion_functor_isContinuous (U : Opens X) :
    U.isOpenEmbedding.functor.IsContinuous
      (Opens.grothendieckTopology ((Opens.toTopCat X).obj U))
      (Opens.grothendieckTopology X) :=
  U.isOpenEmbedding.functor_isContinuous

end OpenEmbedding

section Intersection

/-- The inclusion of `U ⊓ V` into `U`. -/
abbrev infLeftInclusion (U V : Opens X) : space (U ⊓ V) ⟶ space U :=
  homOfLE inf_le_left

/-- The inclusion of `U ⊓ V` into `V`. -/
abbrev infRightInclusion (U V : Opens X) : space (U ⊓ V) ⟶ space V :=
  homOfLE inf_le_right

/-- The left inclusion of a pairwise intersection followed by the open-subset inclusion is the
inclusion of the intersection in the ambient space. -/
@[simp] theorem infLeftInclusion_comp_inclusion (U V : Opens X) :
    infLeftInclusion U V ≫ inclusion U = inclusion (U ⊓ V) := rfl

/-- The right inclusion of a pairwise intersection followed by the open-subset inclusion is the
inclusion of the intersection in the ambient space. -/
@[simp] theorem infRightInclusion_comp_inclusion (U V : Opens X) :
    infRightInclusion U V ≫ inclusion V = inclusion (U ⊓ V) := rfl

end Intersection

section Triple

/-- The inclusion of `U ⊓ V ⊓ W` into `U`. -/
abbrev tripleFirst (U V W : Opens X) : space (U ⊓ V ⊓ W) ⟶ space U :=
  homOfLE (inf_le_left.trans inf_le_left)

/-- The inclusion of `U ⊓ V ⊓ W` into `V`. -/
abbrev tripleSecond (U V W : Opens X) : space (U ⊓ V ⊓ W) ⟶ space V :=
  homOfLE (inf_le_left.trans inf_le_right)

/-- The inclusion of `U ⊓ V ⊓ W` into `W`. -/
abbrev tripleThird (U V W : Opens X) : space (U ⊓ V ⊓ W) ⟶ space W :=
  homOfLE inf_le_right

/-- The inclusion of `U ⊓ V ⊓ W` into `U ⊓ V`. -/
abbrev tripleToPairLeft (U V W : Opens X) : space (U ⊓ V ⊓ W) ⟶ space (U ⊓ V) :=
  homOfLE inf_le_left

/-- The inclusion of `U ⊓ V ⊓ W` into `V ⊓ W`. -/
abbrev tripleToPairCenter (U V W : Opens X) : space (U ⊓ V ⊓ W) ⟶ space (V ⊓ W) :=
  homOfLE (inf_le_inf inf_le_right le_rfl)

/-- The inclusion of `U ⊓ V ⊓ W` into `U ⊓ W`. -/
abbrev tripleToPairOuter (U V W : Opens X) : space (U ⊓ V ⊓ W) ⟶ space (U ⊓ W) :=
  homOfLE (inf_le_inf inf_le_left le_rfl)

/-- The inclusion into `U ⊓ V` followed by its inclusion into `U` is the first projection
from the triple intersection. -/
@[simp] theorem tripleToPairLeft_comp_infLeft (U V W : Opens X) :
    tripleToPairLeft U V W ≫ infLeftInclusion U V = tripleFirst U V W := rfl

/-- The inclusion into `U ⊓ V` followed by its inclusion into `V` is the second projection
from the triple intersection. -/
@[simp] theorem tripleToPairLeft_comp_infRight (U V W : Opens X) :
    tripleToPairLeft U V W ≫ infRightInclusion U V = tripleSecond U V W := rfl

/-- The inclusion into `V ⊓ W` followed by its inclusion into `V` is the second projection
from the triple intersection. -/
@[simp] theorem tripleToPairCenter_comp_infLeft (U V W : Opens X) :
    tripleToPairCenter U V W ≫ infLeftInclusion V W = tripleSecond U V W := rfl

/-- The inclusion into `V ⊓ W` followed by its inclusion into `W` is the third projection
from the triple intersection. -/
@[simp] theorem tripleToPairCenter_comp_infRight (U V W : Opens X) :
    tripleToPairCenter U V W ≫ infRightInclusion V W = tripleThird U V W := rfl

/-- The inclusion into `U ⊓ W` followed by its inclusion into `U` is the first projection
from the triple intersection. -/
@[simp] theorem tripleToPairOuter_comp_infLeft (U V W : Opens X) :
    tripleToPairOuter U V W ≫ infLeftInclusion U W = tripleFirst U V W := rfl

/-- The inclusion into `U ⊓ W` followed by its inclusion into `W` is the third projection
from the triple intersection. -/
@[simp] theorem tripleToPairOuter_comp_infRight (U V W : Opens X) :
    tripleToPairOuter U V W ≫ infRightInclusion U W = tripleThird U V W := rfl

end Triple

end TopCat.Opens.Subspace

end

end
