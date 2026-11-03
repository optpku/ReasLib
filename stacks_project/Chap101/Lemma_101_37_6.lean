/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.UniversallyClosed.Cancellation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Proper.Cancellation

/-!
# Cancellation of universal closedness along a surjection

If a morphism of algebraic stacks over a base is surjective and the composite
to the base is universally closed, then the second factor is universally
closed. In particular, a separated finite type second factor is proper.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.37.6 (1): if `f : X ⟶ Y` is a surjective morphism of algebraic
stacks over `Z` and `X` is universally closed over `Z`, then `Y` is
universally closed over `Z`. -/

/- Lemma 101.37.6 (2): if `f : X ⟶ Y` is a surjective morphism of algebraic
stacks over `Z`, `X` is universally closed over `Z`, and `Y` is separated and
of finite type over `Z`, then `Y` is proper over `Z`. -/

end AlgebraicGeometry.AlgebraicStack
