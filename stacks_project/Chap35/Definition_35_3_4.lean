/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DescentDatum.Effectivity
import StacksCheckRecall

@[expose] public section

open scoped TensorProduct.Right

universe u

/- Definition 35.3.4: a module descent datum `D : Module.DescentDatum R A N`
is effective when there is an `R`-module `M` and an isomorphism of descent data
from the canonical datum on `M ⊗[R] A` to `D`. -/

