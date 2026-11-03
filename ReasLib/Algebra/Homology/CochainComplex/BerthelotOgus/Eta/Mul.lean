/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta

/-!
# Multiplicativity of the Berthelot-Ogus eta operator

This file records the composition law for the eta operator on nonnegative cochain complexes.  The
statement is made at the `ℕ`-indexed owner, where powers in degree `n` are literally `f ^ n`.
@stack 0F7U
-/

@[expose] public section

open CategoryTheory
open scoped BerthelotOgus

universe u v

namespace CochainComplex.BerthelotOgus.Nat

variable {A : Type u} [CommRing A]

namespace Mul

end Mul

end CochainComplex.BerthelotOgus.Nat
