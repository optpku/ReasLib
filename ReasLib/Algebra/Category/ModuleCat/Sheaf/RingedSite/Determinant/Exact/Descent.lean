/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Determinant.Exact.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom.Glue
import Mathlib.Tactic.CrossRefAttribute

/-!
# Descent of local determinant morphisms

The determinant formula associated to a locally split short complex first glues as a morphism
into the exterior algebra of the middle term.  It then factors through the determinant kernel.
This file keeps every piece of non-Prop descent data explicit: a covering family, an actual
splitting on each member, compatibility of the local formulas, and the kernel equation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v t t'

namespace SheafOfModules.RingedSite.Determinant.Exact

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})
variable {S : ShortComplex (ringedSiteModuleCategory J O)}

namespace IsAmbientFormula

end IsAmbientFormula

namespace IsFormula

end IsFormula

-- `ambientFamily`, `IsAmbientFormula`, and `IsFormula` contain only displayed map data.
-- `liftAmbient` receives both its ambient morphism and kernel equation explicitly.
-- `IsAmbientFormula.toDeterminant` still receives the ambient morphism explicitly; the derived
-- kernel equation is only the Prop-valued witness passed to the canonical determinant lift.

end SheafOfModules.RingedSite.Determinant.Exact
