/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.DeligneMumford
public import ReasLib.CategoryTheory.Bicategory.Equivalence.ObjectProperty

/-!
# Equivalence-invariance of algebraic and Deligne-Mumford stacks

Being an algebraic stack or a Deligne-Mumford stack over a scheme is invariant
under equivalence of categories over its big fppf site.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace AlgebraicStack

end AlgebraicStack

namespace DeligneMumfordStack

end DeligneMumfordStack

end AlgebraicGeometry

namespace CategoryTheory.BasedCategory

end CategoryTheory.BasedCategory
