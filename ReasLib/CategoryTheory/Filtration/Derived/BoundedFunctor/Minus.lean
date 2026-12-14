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
# Bounded-above functors on finite filtered derived categories

The homotopy-level graded-piece and forgetful functors are separated from their inversion
conditions and localization lifts.  Each descended functor takes its inversion certificate
explicitly, matching the data/Prop boundary used by the bounded-below API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MorphismProperty

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory C] [HasDerivedCategory (GradedObject ℤ C)]

namespace Minus.GradedPiece

end Minus.GradedPiece

namespace Minus.Forget

end Minus.Forget

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
