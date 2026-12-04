/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.SerreQuotient.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Restriction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Equivalence

/-!
# Derived Serre quotients and equivalences

This module re-exports the bounded-below, bounded-above, and bounded forms of the
derived Serre quotient. Their kernels consist of the objects whose cohomology belongs
to the Serre class. It also re-exports the framework for restricting exact derived
functors to these subcategories and the construction of the functors, unit, and
counit on unbounded derived categories induced by an equivalence of abelian categories.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open CategoryTheory.ObjectProperty.SerreClassLocalization
open CategoryTheory.Equivalence.MapDerivedCategory
open ExactFunctor.Derived

noncomputable section

universe wA wQ wB vA vB uA uB

namespace CategoryTheory.ObjectProperty.SerreClassLocalization.Derived

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (P : ObjectProperty A) [P.IsSerreClass]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wQ} P.isoModSerre.Localization]
variable {B : Type uB} [Category.{vB} B] [Abelian B]
variable [HasDerivedCategory.{wB} B]

namespace Quotient

end Quotient

namespace Plus.Quotient

end Plus.Quotient

namespace Minus.Quotient

end Minus.Quotient

namespace Bounded.Quotient

end Bounded.Quotient

end CategoryTheory.ObjectProperty.SerreClassLocalization.Derived
