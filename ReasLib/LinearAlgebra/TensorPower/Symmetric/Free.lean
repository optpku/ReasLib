/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.TensorPower.Symmetric.UFin

@[expose] public section

open scoped TensorProduct

/-!
# Free symmetric tensor powers

This file supplies the free-module instances for symmetric tensor powers. The universe-polymorphic
instance uses the universe-adjusted index type `UFin n`; a `Fin n` bridge is available when the
coefficient ring lies in `Type`.
-/

namespace SymmetricPower

universe u v

section

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end

section

variable {R : Type} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end

end SymmetricPower
