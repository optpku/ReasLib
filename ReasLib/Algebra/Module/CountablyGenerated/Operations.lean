/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import ReasLib.Algebra.Module.CountablyGenerated.Basic

/-!
# Operations on countably generated modules

This file contains the elementary functorial API for `Module.CountablyGenerated` and
`Module.IsDirectSumOfCountablyGenerated`.  It is independent of projectivity and flatness.
-/

@[expose] public section

universe u v w x

namespace Module.CountablyGenerated

variable {R : Type u} [Semiring R]
variable {M : Type v} {N : Type w}
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

end Module.CountablyGenerated

namespace Module.CountablyGenerated.IsDirectSum

variable {R : Type u} [Semiring R]
variable {M : Type v} {N : Type w}
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

end Module.CountablyGenerated.IsDirectSum

namespace Module.IsDirectSumOfCountablyGenerated

variable {R : Type u} [Semiring R]
variable {M : Type v} {N : Type w}
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

end Module.IsDirectSumOfCountablyGenerated
