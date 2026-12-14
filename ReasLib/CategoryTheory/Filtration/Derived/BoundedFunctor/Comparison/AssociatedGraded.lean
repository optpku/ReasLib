/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor.Comparison

/-!
# Components of bounded associated-graded comparisons

The bounded associated-graded functors become the ambient associated-graded
functor after the canonical inclusions.  This leaf exposes identity components
and naturality without unfolding the generic bounded-derived comparison.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory C] [HasDerivedCategory (GradedObject ℤ C)]

namespace Plus.AssociatedGraded.compInclusionIso

end Plus.AssociatedGraded.compInclusionIso

namespace Minus.AssociatedGraded.compInclusionIso

end Minus.AssociatedGraded.compInclusionIso

namespace Bounded.AssociatedGraded.compInclusionIso

end Bounded.AssociatedGraded.compInclusionIso

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
