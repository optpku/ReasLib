/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import ReasLib.RingTheory.Ideal.LocallyNilpotent
public import ReasLib.RingTheory.Ideal.OneAdd
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Power maps on `1 + I`

This leaf owns the locally nilpotent power-map and quotient-root criteria on
the canonical multiplicative submonoid `Ideal.oneAdd I`.

@stack 0CAP
-/

universe u

namespace Ideal.IsLocallyNilpotent

variable {R : Type u} [CommRing R]

end Ideal.IsLocallyNilpotent
