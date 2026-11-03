/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicStack.QuasiSeparated
public import ReasLib.AlgebraicGeometry.AlgebraicStack.SmoothLocal

/-!
# Noetherian algebraic stacks

An algebraic stack is locally Noetherian when it admits a surjective smooth atlas
from a locally Noetherian scheme. It is Noetherian when it is quasi-compact,
absolutely quasi-separated, and locally Noetherian.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsLocallyNoetherian

end IsLocallyNoetherian

namespace IsNoetherian

end IsNoetherian

end AlgebraicGeometry.AlgebraicStack
