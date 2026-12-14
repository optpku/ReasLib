/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Right-derived comparisons for bounded-below finite filtered functors

These comparison isomorphisms are thin specializations of Mathlib's uniqueness theorem for right
derived functors.  They live in a separate leaf because the graded-piece and forgetful localization
lifts themselves do not depend on Kan-extension infrastructure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MorphismProperty

noncomputable section

universe vA vB uA uB

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable {A : Type uA} [_root_.CategoryTheory.Category.{vA} A] [Abelian A]
variable {B : Type uB} [_root_.CategoryTheory.Category.{vB} B] [Abelian B]
variable [HasDerivedCategory A] [HasDerivedCategory B]
variable [HasDerivedCategory (GradedObject ℤ A)] [HasDerivedCategory (GradedObject ℤ B)]

namespace Plus.GradedPiece.RightDerived

namespace canonicalIso

variable (p : ℤ)
variable {source : HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category A) ⥤
  DerivedCategory.Plus B}

variable {ordinary : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}

end canonicalIso

section Computation

variable (p : ℤ)  
variable {source : HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category A) ⥤ DerivedCategory.Plus B}

variable {ordinary : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}

end Computation

end Plus.GradedPiece.RightDerived

namespace Plus.Forget.RightDerived

namespace canonicalIso

variable {source : HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category A) ⥤
  DerivedCategory.Plus B}

variable {ordinary : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}

end canonicalIso

section Computation

variable {source : HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category A) ⥤ DerivedCategory.Plus B}

variable {ordinary : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}

end Computation

end Plus.Forget.RightDerived

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
