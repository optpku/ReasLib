/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Ideal.Colon

/-!
# Invertible modules and colon ideals

This module reexports Mathlib's theory of invertible modules and the Picard
group of a commutative ring, with tensor product as the group operation. It also
reexports colon ideals, including their specialization to annihilators when the
target submodule is zero.
-/

@[expose] public section

universe u v

namespace Module.Invertible

end Module.Invertible
