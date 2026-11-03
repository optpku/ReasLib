/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Tate
public import ReasLib.RingTheory.RingHom.PseudoCoherent

/-!
# Pseudo-coherent Tate resolutions

This leaf isolates the finiteness refinement for pseudo-coherent ring maps from the foundational
Tate-resolution owner.
-/

@[expose] public section

universe u v w

namespace TateResolution

variable {R : Type u} {S : Type w} [CommRing R] [CommRing S] [Algebra R S]
variable {J : Type v}

end TateResolution
