/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard.SquareZero
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.SquareZeroExtension

/-!
# Picard groups of first-order thickenings

This file transports the square-zero Picard cohomology sequence from the
inverse-image presentation of a first-order thickening to the ambient scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Sheaf
open SheafOfModules
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.KernelIdeal

noncomputable section

universe u

namespace AlgebraicGeometry.IsFirstOrderThickening

variable {X X' : Scheme.{u}} (i : X ⟶ X') [IsFirstOrderThickening i]

variable [hWeakSheafify : HasWeakSheafify
  (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u}]
variable [hLocallyBijective :
  (Opens.grothendieckTopology X.toTopCat).WEqualsLocallyBijective
  AddCommGrpCat.{u}]
variable [hExt : HasExt.{u + 1}
  (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
variable [hExt' : HasExt.{u + 1}
  (Sheaf (Opens.grothendieckTopology X'.toTopCat) AddCommGrpCat.{u})]
variable [hSheafify : HasSheafify
  (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u}]
variable [hSheafify' : HasSheafify
  (Opens.grothendieckTopology X'.toTopCat) AddCommGrpCat.{u}]
variable [hCommRingToRing :
  (Opens.grothendieckTopology X.toTopCat).HasSheafCompose
  (forget₂ CommRingCat.{u} RingCat.{u})]
variable [hRingToAddCommGrp :
  (Opens.grothendieckTopology X.toTopCat).HasSheafCompose
  (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [hForgetCommRing :
  (Opens.grothendieckTopology X.toTopCat).HasSheafCompose
  (CategoryTheory.forget CommRingCat.{u})]
variable [hTypeSheafify : HasWeakSheafify
  (Opens.grothendieckTopology X.toTopCat) (Type u)]

end AlgebraicGeometry.IsFirstOrderThickening
