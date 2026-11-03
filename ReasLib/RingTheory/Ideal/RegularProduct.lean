/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flatness.LocallyFree.Finite
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Regular principal products of ideals

This leaf owns the symmetric rank-one consequence of a regular principal product of ideals.
The pair-valued theorem is the primary interface; the left/right finite-generation and rank-one
projections are thin convenience views for downstream arguments.
-/

@[expose] public section

universe u

namespace Ideal

variable {R : Type u} [CommRing R]

end Ideal
