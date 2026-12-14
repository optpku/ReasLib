/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor.Comparison
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Preadditive.Computation

/-!
# Components of bounded graded-piece comparisons

The bounded graded-piece comparison has two layers: the bounded-to-unbounded
comparison is identity, while evaluation after associated graded is compared
with the composite functor by `Functor.Homotopy.Comp.iso`.  The statements in
this leaf expose exactly that remaining nontrivial component.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory C]

namespace Plus.GradedPiece.compInclusionIso

end Plus.GradedPiece.compInclusionIso

namespace Minus.GradedPiece.compInclusionIso

end Minus.GradedPiece.compInclusionIso

namespace Bounded.GradedPiece.compInclusionIso

end Bounded.GradedPiece.compInclusionIso

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
