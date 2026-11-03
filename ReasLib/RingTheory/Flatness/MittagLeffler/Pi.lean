/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Coherent.Noetherian
public import ReasLib.RingTheory.Coherent.Products
public import ReasLib.RingTheory.Flatness.MittagLeffler

@[expose] public section

/-!
# Powers of Noetherian Rings as Mittag-Leffler Modules

Arbitrary powers of a Noetherian commutative ring are flat Mittag-Leffler modules over the ring.
-/

universe u v

namespace Module

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {A : Type v}

namespace MittagLeffler

end MittagLeffler

end Module
