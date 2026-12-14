/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor.Comparison

/-!
# Components of bounded forgetful comparisons

Forgetting a finite filtration before or after passing from a bounded homotopy
category to the ambient derived category gives canonically identical functors.
This leaf exposes the identity components and their naturality.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory C]

namespace Plus.Forget.compInclusionIso

end Plus.Forget.compInclusionIso

namespace Minus.Forget.compInclusionIso

end Minus.Forget.compInclusionIso

namespace Bounded.Forget.compInclusionIso

end Bounded.Forget.compInclusionIso

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
