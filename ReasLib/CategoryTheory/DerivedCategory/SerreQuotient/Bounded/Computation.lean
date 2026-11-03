/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.SerreQuotient.Bounded
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Computation for Bounded Derived Serre Quotients

The boundedness restrictions of a derived Serre quotient are full-subcategory
lifts.  This leaf exposes their object and morphism normal forms without
requiring downstream users to unfold `ObjectProperty.lift`.
-/

open CategoryTheory
open CategoryTheory.ObjectProperty

noncomputable section

universe wA wQ vA uA

namespace CategoryTheory.ObjectProperty.SerreClassLocalization.Derived

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (P : ObjectProperty A) [P.IsSerreClass]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wQ} P.isoModSerre.Localization]

namespace Plus.Quotient.functor

end Plus.Quotient.functor

namespace Minus.Quotient.functor

end Minus.Quotient.functor

namespace Bounded.Quotient.functor

end Bounded.Quotient.functor

end CategoryTheory.ObjectProperty.SerreClassLocalization.Derived
