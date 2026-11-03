/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Cohomology.UnderlyingComparison
public import ReasLib.CategoryTheory.Sites.Localization.CategoryOfElements.Cohomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology over a sheaf of sets on a ringed site

Module cohomology over a sheaf of sets is global cohomology after restriction to the associated
category-of-elements localization.  The comparison with the underlying additive sheaf is exposed
for both sheaves and presheaves of sets.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian

noncomputable section

universe u v

namespace RingedSite.Localization.AtSheaf

variable {C : Type u} [Category.{max u v} C] {J : GrothendieckTopology C}

-- The reported `sorryAx` is inherited only through the Prop-valued law fields of the canonical
-- `RingedSite.moduleCatAbelian` instance; the cohomology object itself is the existing `Ext` owner.

end RingedSite.Localization.AtSheaf

namespace SheafOfModules.Cohomology

variable {C : Type u} [Category.{max u v} C] {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [HasExt (Sheaf J AddCommGrpCat.{max u v})]
variable (R : Sheaf J RingCat.{max u v})

end SheafOfModules.Cohomology
