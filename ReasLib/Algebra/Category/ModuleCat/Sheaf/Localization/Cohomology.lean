/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Injective
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Cohomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology on localized ringed sites

Cohomology over an object of a ringed site agrees with cohomology at the terminal object of the
corresponding slice site.  The comparison is exposed first on the module-valued derived functor,
then on underlying additive sheaves, and finally as a global-cohomology statement.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v

namespace SheafOfModules.Localization.Cohomology

variable {C : Type u} [Category.{max u v} C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (R : Sheaf J RingCat.{max u v}) (U : C)
variable [(restriction R U : SheafOfModules.{max u v} R ⥤
  SheafOfModules.{max u v} (R.over U)).IsRightAdjoint]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [HasExt (Sheaf J AddCommGrpCat.{max u v})]
variable [HasSheafify (J.over U) AddCommGrpCat.{max u v}]
variable [HasExt (Sheaf (J.over U) AddCommGrpCat.{max u v})]

end SheafOfModules.Localization.Cohomology
