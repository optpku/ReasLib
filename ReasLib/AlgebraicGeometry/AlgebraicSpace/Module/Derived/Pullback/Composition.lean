/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.Functorial
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Limits
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-!
# Composition of pullback on actual cell models

The iterated model first pulls back a displayed source cell model and then applies the displayed
cell replacement again. Its map to the composite model is ordinary pullback of the second
augmentation followed by the actual underived composition isomorphism. Localization supplies
the formal inverse of this specified quasi-isomorphism, so neither direction is selected from a
new invertibility assertion about a total-derived comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.CellModels

variable {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
variable [HasSheafify (smallEtaleTopology Z) AddCommGrpCat.{u}]
variable [(smallEtaleTopology Z).WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u}]
variable [(smallEtaleTopology Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
variable (f : X ⟶ Y) (g : Y ⟶ Z)

end AlgebraicGeometry.AlgebraicSpace.Modules.CellModels
