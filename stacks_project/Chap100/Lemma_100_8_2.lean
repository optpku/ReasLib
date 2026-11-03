/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicStack.Monomorphism
import StacksCheckRecall

/-!
# Base change of monomorphisms of algebraic stacks

Monomorphisms of algebraic stacks are stable under arbitrary 2-fibre-product
base change.
-/

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

/- Lemma 100.8.2: if `f : X ⟶ Y` is a morphism of algebraic stacks and
`g : Z ⟶ Y` is a monomorphism, then the 2-fibre-product projection
`TwoFibreProduct.snd g f : Z ×_Y X ⟶ X` is a monomorphism. -/

