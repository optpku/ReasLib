/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.Ring.Sheaf.LocallyRinged
public import ReasLib.Algebra.Category.Ring.Sheaf.Units
public import ReasLib.CategoryTheory.Sites.Torsor.Basic
public import ReasLib.CategoryTheory.Sites.Torsor.Cohomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Picard classes and unit torsors

The local sheaf of generators of an invertible module carries a natural action by the sheaf of
units. Its torsor class gives the canonical comparison between Picard classes and first
cohomology classes.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.PicardGroup

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (𝒪 : Sheaf J CommRingCat.{max u v})
variable [J.HasSheafCompose
  (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

variable (ℒ : ringedSiteModuleCategory J 𝒪)

section CohomologyClass

variable [HasExt (Sheaf J AddCommGrpCat.{max u v})]

end CohomologyClass

end SheafOfModules.RingedSite.PicardGroup
