/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Koszul.Monoid
public import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of Koszul algebras

A linear form on a module sheaf is an object over the structure module.  A morphism of linear
forms induces the exterior-power map in every degree; these maps assemble into a chain map and,
functorially, into a morphism of commutative Koszul algebras.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

-- Universe-bounded tensor-colimit preservation makes the induced structures larger.
set_option synthInstance.maxSize 1024

universe u v

namespace SheafOfModules.RingedSite.Koszul

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})

/-- The category of module sheaves equipped with a linear form to the structure module. -/
@[stacks 062K "linear forms defining Koszul complexes"]
abbrev LinearForm := Over (unitModule J O)

end SheafOfModules.RingedSite.Koszul
