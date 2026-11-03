/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Etale.Weakly.TensorSquare
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat modules along weakly etale maps

This leaf owns the tensor-square flatness criterion for flat modules.  The multiplication-map
hypothesis is kept explicit so the source-facing theorem does not silently replace it by a global
`Algebra.WeaklyEtale` instance.

@stack 092C
-/

@[expose] public section

open scoped TensorProduct
open Algebra.TensorProduct

universe u v w

namespace Module.Flat

variable {A : Type u} {B : Type v} {N : Type w}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]

end Module.Flat
