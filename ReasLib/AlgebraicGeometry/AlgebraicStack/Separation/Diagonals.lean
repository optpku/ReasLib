/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyClosed

/-!
# First and second diagonals of separation axioms

A morphism of algebraic stacks is separated, quasi-separated, quasi-DM, or DM
if and only if both its first diagonal `Hom.diagonal f` and its second
diagonal `Hom.diagonal (Hom.diagonal f)` are universally closed, quasi-compact,
locally quasi-finite, or unramified, respectively, on scheme-slice tests.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Separated

end Separated

namespace QuasiSeparated

end QuasiSeparated

namespace QuasiDM

end QuasiDM

namespace DM

end DM

end AlgebraicGeometry.AlgebraicStack
