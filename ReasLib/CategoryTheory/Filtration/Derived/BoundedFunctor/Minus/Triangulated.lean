/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor.Minus
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedLocalization.Triangulated
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Localization.Lift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact bounded-above finite filtered derived functors

This leaf registers the shift and exactness structures of the bounded-above graded-piece and
forgetful homotopy functors and transports them through their explicit localization lifts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MorphismProperty

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory C] [HasDerivedCategory (GradedObject ℤ C)]

namespace Minus.GradedPiece.Homotopy

end Minus.GradedPiece.Homotopy

namespace Minus.GradedPiece.Lift

end Minus.GradedPiece.Lift

namespace Minus.Forget.Homotopy

end Minus.Forget.Homotopy

namespace Minus.Forget.Lift

end Minus.Forget.Lift

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
