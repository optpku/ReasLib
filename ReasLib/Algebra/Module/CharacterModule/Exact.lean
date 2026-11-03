/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Exactness of additive character duality
-/

universe u v w

namespace CharacterModule

variable {A : Type u} {B : Type v} {C : Type w}
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/- Proof strategy: apply `LinearMap.exact_lcomp_of_exact_of_surjective` over
`ℤ` with target `AddCircle (1 : ℚ)`, then identify `LinearMap.lcomp` with
`CharacterModule.dual`. -/

end CharacterModule
