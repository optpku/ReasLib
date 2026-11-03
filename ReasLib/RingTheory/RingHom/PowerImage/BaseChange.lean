/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.BaseChange
public import ReasLib.RingTheory.RingHom.PowerImage
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change for power-image generation

@stack 0EUH

The primary statements take the two ring homomorphisms defining a tensor-product
base change. Ambient-algebra specializations are separate conveniences for
callers whose tensor-product instances are already fixed.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace PowerImage

namespace BaseChange

end BaseChange

namespace Pair

namespace BaseChange

end BaseChange

end Pair

namespace SquareCube

namespace BaseChange

end BaseChange

end SquareCube

end PowerImage

end RingHom
