/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.DerivedComparison
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open AlgebraicGeometry.GroupoidsOver
open scoped Bicategory

noncomputable section

universe u z

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable   [UnivLE.{u + 1, z}]

/- 104.3.2.1 (1) The canonical smooth module comparison. -/

/- 104.3.2.1 (2) The canonical flat module comparison. -/

/- 104.3.2.1 (3) The canonical smooth abelian-sheaf comparison. -/

/- 104.3.2.1 (4) The canonical flat abelian-sheaf comparison. -/

