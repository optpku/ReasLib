/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.PseudoCatenary.FiniteType
import StacksCheckRecall

/-!
# Pseudo-catenary algebraic stacks along locally of finite type morphisms

A morphism of algebraic stacks that is locally of finite type into a
pseudo-catenary locally Noetherian target has pseudo-catenary source.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 107.5.16: if `X` is a pseudo-catenary locally Noetherian algebraic
stack and `f : Y ⟶ X` is locally of finite type, then there exists a smooth
surjective morphism `V ⟶ Y` whose source is a universally catenary scheme,
hence `Y` is pseudo-catenary. Local Noetherianity of `X` follows from its
pseudo-catenary hypothesis. -/

end AlgebraicGeometry.AlgebraicStack
