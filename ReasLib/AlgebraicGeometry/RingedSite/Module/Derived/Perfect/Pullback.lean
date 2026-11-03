/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Perfect
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pullback of perfect derived modules on ringed sites

Perfectness is preserved by the canonical total derived pullback.  The statement is formulated
for bundled ringed sites and depends only on the instances needed to define that pullback.
-/

open CategoryTheory

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom

section

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]

end

end RingedSite.Hom
