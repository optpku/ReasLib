/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Endomorphisms detected on a submodule quotient

@stack 0H7M

This leaf records the two elementary endomorphism criteria used by quotient-gluing arguments.  The
submodule is arbitrary; ideal multiples and other concrete presentations belong to their own
specialized leaves.
-/

@[expose] public section

universe u v

namespace LinearMap

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end LinearMap
