/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.ClosedImmersion.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.ProjectionFormula.ClosedEmbedding
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Local
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PseudoCoherent
public import ReasLib.CategoryTheory.Monoidal.Adjunction.SupportedTensor

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X Z : Scheme.{u}} (i : Z ⟶ X)
variable [IsClosedImmersion i] [PseudoCoherent i]

variable [HasWeakSheafify (Opens.grothendieckTopology Z.toRingedSpace) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology Z.toRingedSpace).WEqualsLocallyBijective
  AddCommGrpCat.{u}]

end AlgebraicGeometry.Scheme.DerivedQCoh
