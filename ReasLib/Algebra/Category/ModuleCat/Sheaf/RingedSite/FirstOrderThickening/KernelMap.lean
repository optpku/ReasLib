/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal.Exact

/-!
# Underlying additive maps after restriction of scalars

For a map of sheaves of rings `α : O ⟶ O'`, `toAdditive` takes an
`O`-linear map into the restriction of an `O'`-module and returns the
corresponding map of abelian sheaves. It forgets the source and target module
structures and uses the canonical identification of the target's underlying
abelian sheaf before and after restriction of scalars.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.FirstOrderThickening

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The underlying additive sheaf map of an 𝒪-module morphism landing in a restriction of
scalars. -/
def toAdditive {O O' : Sheaf J CommRingCat.{w}} (α : O ⟶ O')
    {M : SheafOfModules (Sheaf.ringSheafOfComm O)} {N : SheafOfModules (Sheaf.ringSheafOfComm O')}
    (φ : M ⟶ (restrictionAlong α).obj N) :
    (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm O)).obj M ⟶
      (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm O')).obj N :=
  (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm O)).map φ ≫
    (SheafOfModules.restrictScalarsCompToSheaf (Sheaf.ringSheafOfCommMap α)).hom.app N

variable {OB' OB O' O : Sheaf J CommRingCat.{w}}

end SheafOfModules.RingedSite.FirstOrderThickening
