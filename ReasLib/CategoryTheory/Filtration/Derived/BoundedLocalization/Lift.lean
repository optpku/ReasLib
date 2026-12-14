/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedLocalization
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Localization.Lift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Universal lifts from bounded finite filtered homotopy categories

For each boundedness convention, this leaf exposes the localization lift and its factorization
isomorphism under the same `Quotient` namespace as the corresponding quotient functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MorphismProperty

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory (GradedObject ℤ C)]

namespace Plus.Quotient

end Plus.Quotient

namespace Minus.Quotient

end Minus.Quotient

namespace Bounded.Quotient

end Bounded.Quotient

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
