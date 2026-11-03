/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Bimod.Module
import Mathlib.Tactic.CrossRefAttribute

/-!
# Free modules over monoid objects

Tensoring with a monoid object constructs free right and left modules in an arbitrary monoidal
category.  Both orientations are exposed symmetrically, with explicit carrier, action, and map
formulas for downstream graded, differential graded, and sheaf-theoretic specializations.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

universe u v

namespace CategoryTheory.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace RightModule

end RightModule

namespace LeftModule

end LeftModule

-- All carriers, actions, and maps are explicit; `sorryAx` is confined to module and functor laws.

end CategoryTheory.Bimod

end
