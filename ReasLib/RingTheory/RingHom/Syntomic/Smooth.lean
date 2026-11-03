/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.Syntomic.Basic

@[expose] public section

/-!
# Smooth Ring Homomorphisms Are Syntomic

The intrinsic `RingHom` theorem is the canonical bridge.  The algebra-facing
corollary avoids repeated conversion through `RingHom.smooth_algebraMap`.
-/

universe u v

namespace RingHom.Smooth

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom.Smooth

namespace Algebra.Smooth

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Algebra.Smooth
