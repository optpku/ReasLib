/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.BaseChange
public import ReasLib.RingTheory.RingHom.PowerGeneration
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change of prime-power generation

The primary API accepts the two ring maps defining a tensor-product base
change.  The ambient-algebra specialization is provided separately for code
already expressed with an `Algebra R R'` instance.
-/

@[expose] public section

universe u v w

namespace RingHom

namespace PowerGeneration

namespace BaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end BaseChange

end PowerGeneration

end RingHom
