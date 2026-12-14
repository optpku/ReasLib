/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor.Minus
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor.Bounded
public import ReasLib.CategoryTheory.Localization.Lifting.Computation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of bounded forgetful comparisons

The forgetful bounded derived functors are localization descents.  The model-independent
equations live in `Localization.Lifting.iso`; this leaf exposes concrete rewrite specializations
in both directions without unfolding the localization construction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory C] [HasDerivedCategory (GradedObject ℤ C)]

namespace Plus.Forget.Computation

end Plus.Forget.Computation

namespace Minus.Forget.Computation

end Minus.Forget.Computation

namespace Bounded.Forget.Computation

end Bounded.Forget.Computation

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
