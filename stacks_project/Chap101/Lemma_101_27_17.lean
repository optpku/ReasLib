/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation.Fppf
import StacksCheckRecall

/-!
# Cancellation of separatedness along an fppf universally injective morphism

If `X ⟶ Y` is surjective, flat, locally of finite presentation, and
universally injective, and if `X ⟶ Z` is separated, then `Y ⟶ Z` is
separated.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Separated

/- Lemma 101.27.17: Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of algebraic
stacks. If `f` is surjective, flat, locally of finite presentation, and
universally injective, and if `f ≫ g` is separated, then `g` is separated. -/

end AlgebraicGeometry.AlgebraicStack.Separated
