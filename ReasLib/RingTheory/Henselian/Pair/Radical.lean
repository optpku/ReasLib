/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation
public import ReasLib.RingTheory.Henselian.Pair.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pair Henselization depends only on the closed subset

The chosen Henselization ring of `(A, I)` depends, up to a unique compatible `A`-algebra
equivalence, only on the closed subset `V(I)`.

@stack 0F0L
-/

@[expose] public section

open PrimeSpectrum
open scoped PrimeSpectrum

universe u

noncomputable section

namespace RingPairCat

variable {A : Type u} [CommRing A]
variable [henselianPairInclusion.IsRightAdjoint]

end RingPairCat
