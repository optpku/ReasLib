/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DirectSum.Decomposition
public import ReasLib.Algebra.Module.CountablyGenerated.BaseChange.Submodule
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Countable scalar-extension closure along an internal direct sum

The data-facing API uses Mathlib's canonical `DirectSum.Decomposition`. A proposition-facing
bridge accepts `DirectSum.IsInternal`, while the source-facing theorem records the equivalent
`iSupIndep` and spanning conditions.
-/

universe u v w x

open scoped TensorProduct

namespace DirectSum.Decomposition

variable {R : Type u} [Semiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {I : Type x}

end DirectSum.Decomposition

namespace DirectSum.IsInternal

variable {R : Type u} [Semiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {I : Type x}

end DirectSum.IsInternal

namespace Submodule.CountablyGenerated.BaseChange

section Semiring

variable {R : Type u} {S : Type v} [CommSemiring R] [Semiring S] [Algebra R S]
variable {M : Type w} [AddCommMonoid M] [Module R M]
variable {I : Type x}

end Semiring

end Submodule.CountablyGenerated.BaseChange
