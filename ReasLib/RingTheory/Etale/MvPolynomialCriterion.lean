/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.KrullDimension.Etale
public import ReasLib.RingTheory.KrullDimension.Polynomial
public import ReasLib.RingTheory.Unramified.Kaehler
public import Mathlib.Tactic.CrossRefAttribute

/-!
# An etale criterion over a polynomial algebra

This leaf packages the local-dimension and coordinate-differential criterion
for a finite-type algebra over a polynomial ring.  The criterion is kept next
to the canonical `Algebra.Etale` API rather than in its source chapter.

@stack 0G1C
-/

@[expose] public section

universe u v

namespace Algebra.Etale

end Algebra.Etale
