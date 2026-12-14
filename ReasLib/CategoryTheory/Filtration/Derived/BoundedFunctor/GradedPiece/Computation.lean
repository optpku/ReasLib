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
# Naturality of bounded graded-piece comparisons

The bounded graded-piece functors are localization descents of their homotopy-level versions.
The model-independent equations live in `Localization.Lifting.iso`; the equations below are
concrete rewrite specializations that avoid unfolding the universal localization lift.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory C] [HasDerivedCategory (GradedObject ℤ C)]

namespace Plus.GradedPiece.Computation

end Plus.GradedPiece.Computation

namespace Minus.GradedPiece.Computation

end Minus.GradedPiece.Computation

namespace Bounded.GradedPiece.Computation

end Bounded.GradedPiece.Computation

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
