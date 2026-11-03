/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.GlobalDimension.Basic

/-!
# Global dimension of regular local rings

This leaf packages the ring-level consequence of the regular-local module-depth bound. The
module-wise projective-dimension theorem remains in the lighter ProjectiveDimension leaf.
-/

@[expose] public section

universe u

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

end IsRegularLocalRing
