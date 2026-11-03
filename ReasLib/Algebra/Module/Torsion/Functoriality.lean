/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic

import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of torsion by an element

A ring homomorphism carries elements killed by `a` to elements killed by `a` after restriction of
scalars.  This file owns the resulting linear map between the two torsion submodules.

@stack 0BNT
-/

@[expose] public section

noncomputable section

universe u v

namespace Submodule

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S]

end Submodule
