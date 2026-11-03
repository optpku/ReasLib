/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.Adic.BaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Split descent of adic formal smoothness

@stack 07EH
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace RingHom

open Algebra.TensorProduct

variable {R : Type u} {S : Type v} {R' : Type w}
variable [CommRing R] [CommRing S] [CommRing R']
variable [Algebra R S] [Algebra R R']

end RingHom
