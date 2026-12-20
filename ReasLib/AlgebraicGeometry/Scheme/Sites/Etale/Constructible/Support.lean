/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Geometric stalks and support on the small étale site

For a morphism of sheaves of sets, this module defines the loci where the
geometric stalk map is injective, surjective, or isomorphic to a fixed map of
sets. Each locus consists of scheme points admitting a geometric point above
them where the condition holds.

For sheaves of abelian groups and of modules, support is the locus of nonzero
geometric stalks. In the module case the stalk is taken after forgetting to
abelian groups.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open Topology

universe u

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}}

/-- The geometric stalk of a set-valued small-étale sheaf at a geometric point. -/
noncomputable def geometricStalkSet
    (F : Sheaf X.smallEtaleTopology (Type (u + 1)))
    (xbar : Scheme.GeometricPoint X) : Type (u + 1) :=
  (@Scheme.pointSmallEtale X xbar.K inferInstance
      (@IsSepClosed.of_isAlgClosed xbar.K inferInstance xbar.isAlgClosed) xbar.hom).presheafFiber.obj F.1

/-- The map induced on geometric set stalks by a morphism of étale sheaves. -/
noncomputable def geometricStalkMap
    {F G : Sheaf X.smallEtaleTopology (Type (u + 1))} (φ : F ⟶ G)
    (xbar : Scheme.GeometricPoint X) : geometricStalkSet F xbar → geometricStalkSet G xbar :=
  (@Scheme.pointSmallEtale X xbar.K inferInstance
      (@IsSepClosed.of_isAlgClosed xbar.K inferInstance xbar.isAlgClosed)
      xbar.hom).presheafFiber.map φ.hom

/-- The locus of scheme points at which a geometric stalk map is surjective. -/
noncomputable def surjectiveStalkLocus
    {F G : Sheaf X.smallEtaleTopology (Type (u + 1))} (φ : F ⟶ G) : Set X :=
  {x | ∃ xbar : Scheme.GeometricPoint X,
    xbar.image = x ∧ Function.Surjective (geometricStalkMap φ xbar)}

/-- The locus of scheme points at which a geometric stalk map is injective. -/
noncomputable def injectiveStalkLocus
    {F G : Sheaf X.smallEtaleTopology (Type (u + 1))} (φ : F ⟶ G) : Set X :=
  {x | ∃ xbar : Scheme.GeometricPoint X,
    xbar.image = x ∧ Function.Injective (geometricStalkMap φ xbar)}

/-- The locus where a geometric stalk map is isomorphic to a prescribed map of sets. -/
noncomputable def isoToMapStalkLocus
    {F G : Sheaf X.smallEtaleTopology (Type (u + 1))} (φ : F ⟶ G)
    {A B : Type (u + 1)} (f : A → B) : Set X :=
  {x | ∃ xbar : Scheme.GeometricPoint X, xbar.image = x ∧
    ∃ eF : geometricStalkSet F xbar ≃ A, ∃ eG : geometricStalkSet G xbar ≃ B,
      eG ∘ geometricStalkMap φ xbar = f ∘ eF}

/-- The geometric stalk of an abelian sheaf on the small étale site. -/
noncomputable def geometricStalkAddCommGrp
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (xbar : Scheme.GeometricPoint X) : AddCommGrpCat.{u + 1} :=
  (@Scheme.pointSmallEtale X xbar.K inferInstance
      (@IsSepClosed.of_isAlgClosed xbar.K inferInstance xbar.isAlgClosed) xbar.hom).presheafFiber.obj F.1

/-- The support of an abelian étale sheaf is the locus of nonzero geometric stalks. -/
noncomputable def abelianSheafSupport
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) : Set X :=
  {s | ∃ sbar : Scheme.GeometricPoint X,
    sbar.image = s ∧ ¬ IsZero (geometricStalkAddCommGrp F sbar)}

/-- The geometric stalk of a sheaf of modules, regarded as an additive-group object. -/
noncomputable def geometricStalkModule
    {Λ : Type (u + 1)} [Ring Λ] (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (xbar : Scheme.GeometricPoint X) : AddCommGrpCat.{u + 1} :=
  (@Scheme.pointSmallEtale X xbar.K inferInstance
      (@IsSepClosed.of_isAlgClosed xbar.K inferInstance xbar.isAlgClosed) xbar.hom).presheafFiber.obj
    (F.1 ⋙ forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})

/-- The support of an étale sheaf of modules is the locus of nonzero forgotten geometric stalks. -/
noncomputable def moduleSheafSupport
    {Λ : Type (u + 1)} [Ring Λ] (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) : Set X :=
  {s | ∃ sbar : Scheme.GeometricPoint X,
    sbar.image = s ∧ ¬ IsZero (geometricStalkModule F sbar)}

end CategoryTheory.Sheaf
