/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Restriction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.HigherDirectImage
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module-valued cohomology presheaves and higher direct images

This leaf keeps the module structure throughout the comparison in Lemma 21.7.4.  The
underlying-additive statement is a view of this comparison, not its primary owner.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe uX vX uY vY w z

namespace RingedSite.Hom.HigherDirectImage.Presheaf

section Derived

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]

end Derived

end RingedSite.Hom.HigherDirectImage.Presheaf
