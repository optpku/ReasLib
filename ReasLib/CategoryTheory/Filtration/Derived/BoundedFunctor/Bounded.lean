/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedLocalization.Lift
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded functors on finite filtered derived categories

This module is the two-sided bounded counterpart of the `Plus` and `Minus` APIs.  Concrete
homotopy functors, inversion conditions, and localization lifts are separate, and every descended
functor receives its inversion certificate explicitly.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MorphismProperty

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory C] [HasDerivedCategory (GradedObject ℤ C)]

namespace Bounded.GradedPiece

end Bounded.GradedPiece

namespace Bounded.Forget

end Bounded.Forget

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
