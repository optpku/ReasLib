/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic

/-!
# Quasi-compact algebraic stacks

An algebraic stack is quasi-compact when it admits a surjective smooth atlas
from a quasi-compact scheme. This is equivalent to quasi-compactness of its
topological space of points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsQuasiCompact

end IsQuasiCompact

end AlgebraicGeometry.AlgebraicStack
