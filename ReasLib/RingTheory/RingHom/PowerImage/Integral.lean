/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.PowerImage
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Integrality from power-image generation

This leaf separates the elementary integrality consequence from the definition
of power-image generation.  It remains useful without spectral or tensor-product
infrastructure.
-/

@[expose] public section

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace PowerImage

end PowerImage

namespace PowerImage.Pair

end PowerImage.Pair

namespace PowerImage.SquareCube

end PowerImage.SquareCube

end RingHom
