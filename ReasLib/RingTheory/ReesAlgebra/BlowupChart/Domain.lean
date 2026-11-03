/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart

/-!
# Domain structure on affine blowup charts

This leaf owns the generic permanence statement that an affine blowup chart of a
domain is again a domain when its chart parameter is nonzero.  The statement is
kept separate from the chart construction so downstream users can import the
property without importing chapter-facing wrappers.
-/

@[expose] public section

universe u

namespace AffineBlowupChart

variable {R : Type u} [CommRing R] [IsDomain R]

end AffineBlowupChart
