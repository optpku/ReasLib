/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation.Diagonals
import StacksCheckRecall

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

/- Lemma 101.6.5 (1): a morphism `f : X ⟶ Y` of algebraic stacks is
separated if and only if the first diagonal `Hom.diagonal f` and the second
diagonal `Hom.diagonal (Hom.diagonal f)` are universally closed. -/

end Separated

namespace QuasiSeparated

/- Lemma 101.6.5 (2): a morphism `f : X ⟶ Y` of algebraic stacks is
quasi-separated if and only if the first diagonal `Hom.diagonal f` and the
second diagonal `Hom.diagonal (Hom.diagonal f)` are quasi-compact. -/

end QuasiSeparated

namespace QuasiDM

/- Lemma 101.6.5 (3): a morphism `f : X ⟶ Y` of algebraic stacks is
quasi-DM if and only if the first diagonal `Hom.diagonal f` and the second
diagonal `Hom.diagonal (Hom.diagonal f)` are locally quasi-finite. -/

end QuasiDM

namespace DM

/- Lemma 101.6.5 (4): a morphism `f : X ⟶ Y` of algebraic stacks is DM if
and only if the first diagonal `Hom.diagonal f` and the second diagonal
`Hom.diagonal (Hom.diagonal f)` are unramified. -/

end DM

end AlgebraicGeometry.AlgebraicStack
