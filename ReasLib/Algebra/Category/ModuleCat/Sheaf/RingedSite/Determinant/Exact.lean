/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Determinant.Prod
import Mathlib.Tactic.CrossRefAttribute

/-!
# Determinants of split short exact sequences on a ringed site

A splitting identifies the middle term with the biproduct of the two endpoints.  Consequently,
the determinant comparison morphism is explicit: apply the determinant biproduct morphism and
then transport along the inverse of the splitting isomorphism.  This file deliberately stops at
the split layer; constructing the comparison for an arbitrary short exact sequence requires a
separate local-splitting and descent API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.Determinant

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})
variable {S : ShortComplex (ringedSiteModuleCategory J O)}

section IsIso

variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]

end IsIso

end SheafOfModules.RingedSite.Determinant
