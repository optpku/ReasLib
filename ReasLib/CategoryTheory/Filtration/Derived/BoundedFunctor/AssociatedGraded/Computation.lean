/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor.AssociatedGraded
public import ReasLib.CategoryTheory.Localization.Lifting.Computation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of bounded associated-graded comparisons

The bounded associated-graded functors are descended from the corresponding homotopy functors.
The model-independent equations live in `Localization.Lifting.iso`; this leaf retains
rewrite-ready specializations under the concrete bounded functor namespaces.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory C] [HasDerivedCategory (GradedObject ℤ C)]

namespace Plus.AssociatedGraded.Computation

end Plus.AssociatedGraded.Computation

namespace Minus.AssociatedGraded.Computation

end Minus.AssociatedGraded.Computation

namespace Bounded.AssociatedGraded.Computation

end Bounded.AssociatedGraded.Computation

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
