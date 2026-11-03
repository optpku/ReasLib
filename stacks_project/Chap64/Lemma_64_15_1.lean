/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Trace.GroupAlgebra
import StacksCheckRecall

@[expose] public section

open Ring
open scoped MonoidAlgebra Ring

universe u v

namespace MonoidAlgebra

/- Lemma 64.15.1. Writing `1` for the identity of `G` (source `e`), the
identity-coefficient map `Λ[G] ⟶ Λ♮` sending `x` to
`CommutatorQuotient.mk (x.coeff 1)` factors through `(Λ[G])♮`. The induced
additive map is `epsilon : (Λ[G])♮ →+ Λ♮`. -/

end MonoidAlgebra
