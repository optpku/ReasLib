/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.CountablyGenerated.Basic

@[expose] public section

/-!
# Countably generated submodules

This file supplies the elementary complete-lattice operations on countably generated submodules.
It is independent of tensor products and change of rings.
-/

universe u v w

namespace Submodule.CountablyGenerated

variable {R : Type u} [Semiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

end Submodule.CountablyGenerated

namespace Submodule

variable {R : Type u} [Semiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

end Submodule
