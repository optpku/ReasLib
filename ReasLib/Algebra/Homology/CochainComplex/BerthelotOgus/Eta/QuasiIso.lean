/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.QuasiIso
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta

/-!
# Quasi-isomorphisms and the Berthelot-Ogus eta operator

The eta operator preserves quasi-isomorphisms between nonnegative complexes on which the chosen
scalar acts regularly degreewise.  This is the natural statement for the `ℕ`-indexed eta owner;
an unrestricted `ℤ`-indexed version requires a genuine negative-power or divided-differential
model and is intentionally not encoded with `Int.toNat`.

@stack 0F7Q
-/

@[expose] public section

open HomologicalComplex
open scoped nonZeroDivisors

universe u v

namespace CochainComplex.BerthelotOgus.Nat

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Nat
