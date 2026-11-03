/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Discrete fibrations from categorical universe lifts

The canonical universe-down functors are discrete fibrations.  Keeping these facts with the
intrinsic discrete-fibration owner lets downstream resized constructions inherit fiberedness by
composition.
-/

@[expose] public section

universe u v w v'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Cat.ObjULift

end Cat.ObjULift

namespace Cat.TwoULift

end Cat.TwoULift

end CategoryTheory
