/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.Principal

import Mathlib.Tactic.CrossRefAttribute

/-!
# Regular elements in principal-adic completions

A regular element remains regular in its principal-adic completion.

@stack 0BNS
-/

@[expose] public section

universe u

open scoped nonZeroDivisors

namespace AdicCompletion

variable {R : Type u} [CommRing R]

end AdicCompletion
