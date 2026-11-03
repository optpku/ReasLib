/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.Perfect.Basic
public import ReasLib.RingTheory.Regular.RingMap

/-!
# Perfect maps from regular rings

This leaf records the finite-dimensional regular-base criterion for perfect
finite type algebra maps.

@stack 067K
-/

@[expose] public section

universe u v

namespace Algebra

/- Proof strategy: use the Noetherian finite-type instance for pseudo-coherence. Finite-dimensional
regularity bounds the global dimension of `A`, hence gives finite Tor dimension to the `A`-module
`B`; conclude with `RingHom.isPerfectRingMap_iff`. -/

end Algebra
