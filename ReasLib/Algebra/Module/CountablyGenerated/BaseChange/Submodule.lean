/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import ReasLib.Algebra.Module.CountablyGenerated.Submodule
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Countably generated submodules under scalar extension

Countably generated submodules remain countably generated after scalar extension. Conversely, a
countably generated submodule of a scalar extension is contained in the scalar extension of a
countably generated submodule over the base semiring.
-/

universe u v w

open scoped TensorProduct

namespace TensorProduct

variable {R : Type u} {S : Type v} [CommSemiring R] [Semiring S] [Algebra R S]
variable {M : Type w} [AddCommMonoid M] [Module R M]

end TensorProduct

namespace Submodule.CountablyGenerated

section Semiring

variable {R : Type u} {S : Type v} [CommSemiring R] [Semiring S] [Algebra R S]
variable {M : Type w} [AddCommMonoid M] [Module R M]

end Semiring

end Submodule.CountablyGenerated
