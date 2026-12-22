/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Underlying.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CardinalGeneration
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.CardinalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.InjectiveResolution
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Square
public import ReasLib.CategoryTheory.Sites.Cohomology.SectionsComparison
public import ReasLib.Topology.Sheaf.Derived.Basic

/-!
# Cohomology on open subsets for quasicoherent modules

This module compares right-derived sections in the category of quasicoherent modules with
cohomology of the underlying additive sheaf on an open subset.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

/-- The abelian-group-valued sections functor on an open subset, restricted to quasicoherent
modules. -/
abbrev openSectionsFunctor (X : Scheme.{u}) (U : TopologicalSpace.Opens X.carrier) :
    QCoh X ⥤ AddCommGrpCat.{u} :=
  inclusion X ⋙ Scheme.Modules.toRingedSpace X ⋙
    RingedSpace.moduleSectionsAsAbelianFunctor X.toRingedSpace U

end AlgebraicGeometry.Scheme.QCoh
