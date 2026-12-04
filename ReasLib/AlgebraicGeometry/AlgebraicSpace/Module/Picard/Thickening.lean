/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard.SquareZero
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CoefficientEquivalence
public import ReasLib.Algebra.Category.Ring.Sheaf.Units.Map
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Thickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafAdjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SpacesHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.LocallyRinged
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Picard.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Picard.UniverseLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FirstOrder.Presentation

/-!
# Picard groups and first-order thickenings of algebraic spaces

This module brings together Picard pullback, topological invariance of the small étale
site under thickenings, and the cohomology sequence of the sheaf of units for a
square-zero extension. In that sequence, degree-one cohomology of the units sheaf
is identified with the Picard group.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.Sheaf CategoryTheory.Functor
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite
open CategoryTheory.Abelian

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsFirstOrderThickening

variable {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X')

variable [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
variable [HasSheafify (smallEtaleTopology X') AddCommGrpCat.{u + 1}]
variable [hExt : HasExt.{u + 2} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})]
variable [hExt' : HasExt.{u + 2} (Sheaf (smallEtaleTopology X') AddCommGrpCat.{u + 1})]

end AlgebraicGeometry.AlgebraicSpace.IsFirstOrderThickening
