/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Maximal ideals and local ring homomorphisms

This leaf owns the small ring-map API relating maximal-ideal preservation,
locality, and powers of maximal ideals.  It is intentionally independent of
the broader affine-local property API in `RingHom.Local`.
-/

namespace RingHom

/-- A ring homomorphism between local rings maps the source maximal ideal
onto the target maximal ideal. This is stronger than merely being local. -/
@[stacks 07FH "maximal-ideal-preserving local map"]
def MapsMaximalIdeal {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) : Prop :=
  Ideal.map f (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal S

namespace IsLocalHom

end IsLocalHom

end RingHom
