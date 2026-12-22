/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.Topology.Sheaves.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening

/-!
# Relative first-order thickening diagrams of sheaves on a space

A first-order thickening is a locally surjective square-zero morphism of commutative ring
sheaves. A relative diagram on one space consists of four such thickenings, compatible
structure maps, and a map of kernel ideals. A morphism between the two thickened total
ring sheaves is separate data, whose compatibility is expressed by a fitting predicate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite
open TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.FirstOrderThickening

variable {X : TopCat.{u}}
variable [(Opens.grothendieckTopology X).HasSheafCompose
    (forget₂ CommRingCat.{u} RingCat.{u})]
variable [(Opens.grothendieckTopology X).HasSheafCompose
    (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify (Opens.grothendieckTopology X) CommRingCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective CommRingCat.{u}]
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The underlying additive sheaf map of an `𝒪`-module morphism landing in a restriction of
scalars. -/
def toAdditive {O O' : CategoryTheory.Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
    (α : O ⟶ O') {M : SheafOfModules (CategoryTheory.Sheaf.ringSheafOfComm (J := Opens.grothendieckTopology X) O)}
    {N : SheafOfModules (CategoryTheory.Sheaf.ringSheafOfComm (J := Opens.grothendieckTopology X) O')}
    (φ : M ⟶ (restrictionAlong α).obj N) :
    (SheafOfModules.toSheaf (CategoryTheory.Sheaf.ringSheafOfComm (J := Opens.grothendieckTopology X) O)).obj M ⟶
      (SheafOfModules.toSheaf (CategoryTheory.Sheaf.ringSheafOfComm (J := Opens.grothendieckTopology X) O')).obj N :=
  (SheafOfModules.toSheaf (CategoryTheory.Sheaf.ringSheafOfComm (J := Opens.grothendieckTopology X) O)).map φ ≫
    (SheafOfModules.restrictScalarsCompToSheaf (Sheaf.ringSheafOfCommMap α)).hom.app N

variable {OS' OS OX' OX : CategoryTheory.Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}

namespace RelativeDiagram

variable {OX1 OX1' OS1 OS1' OX2 OX2' OS2 OS2' :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
variable {πX1 : OX1' ⟶ OX1} {πS1 : OS1' ⟶ OS1}
variable {πX2 : OX2' ⟶ OX2} {πS2 : OS2' ⟶ OS2}
variable [IsFirstOrderThickening πX1] [IsFirstOrderThickening πS1]
variable [IsFirstOrderThickening πX2] [IsFirstOrderThickening πS2]

end RelativeDiagram

end TopCat.Sheaf.FirstOrderThickening
