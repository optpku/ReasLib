/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Limits
public import ReasLib.CategoryTheory.Functor.Algebraic.Instances
public import ReasLib.Topology.Sheaf.Support
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Basic
public import ReasLib.Topology.Sheaf.Zero

/-!
# Sections with support in a closed subset: kernel model

This module defines sections vanishing on the open complement as the kernel of the canonical
restriction map. The kernel functor and its inclusion are coefficient-generic. For additive
sheaves, this kernel is the usual sheaf of sections supported on the closed subset.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

noncomputable section

universe w u

namespace TopCat.Sheaf.ClosedSubset.SectionsWithSupport

variable {X : TopCat.{w}} {Z : Set X}
variable {C : Type u} [Category.{w} C]
variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{w} C FC]
variable [IsAlgebraicStructure C (CategoryTheory.forget C)]
variable [HasColimits C] [HasZeroMorphisms C]

/-- The canonical map from a sheaf to the pushforward of its restriction to the open
complement of a closed subset. -/
abbrev restrictionToComplement
    (hZ : IsClosed Z) (F : X.Sheaf C) :
    F ⟶
      (Sheaf.pushforward C (openComplementInclusion hZ)).obj
        ((Sheaf.pullback C (openComplementInclusion hZ)).obj F) :=
  (Sheaf.pullbackPushforwardAdjunction C (openComplementInclusion hZ)).unit.app F

/-- The coefficient-generic functor of sections vanishing on the open complement of `Z`. -/
noncomputable def ambientFunctor (hZ : IsClosed Z) :
    CategoryTheory.Functor (X.Sheaf C) (X.Sheaf C) :=
  kernel (Sheaf.pullbackPushforwardAdjunction C (openComplementInclusion hZ)).unit

/-- The natural inclusion of sections vanishing on the complement into the ambient sheaf. -/
noncomputable def ambientInclusion (hZ : IsClosed Z) :
    ambientFunctor (C := C) hZ ⟶ Functor.id (X.Sheaf C) :=
  kernel.ι (Sheaf.pullbackPushforwardAdjunction C (openComplementInclusion hZ)).unit

/-- The ambient sheaf of sections vanishing on the open complement. -/
abbrev object (hZ : IsClosed Z) (F : X.Sheaf C) : X.Sheaf C :=
  (ambientFunctor (C := C) hZ).obj F

/-- The canonical inclusion of sections vanishing on the complement into the ambient sheaf. -/
abbrev inclusion (hZ : IsClosed Z) (F : X.Sheaf C) : object hZ F ⟶ F :=
  (ambientInclusion (C := C) hZ).app F

section AddCommGrp

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]

end AddCommGrp

end TopCat.Sheaf.ClosedSubset.SectionsWithSupport

end
