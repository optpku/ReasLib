/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RelativeCycle.Hilbert.DiscreteValuationRing
import StacksCheckRecall

/-!
# Lemma 62.6.10

Surjectivity of the Hilbert cycle-class homomorphism over a discrete valuation
ring.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.RelativeCycle

/- Lemma 62.6.10: if `f : X ⟶ S` is of finite type and `S` is the spectrum of a
discrete valuation ring, then for every `r ≥ 0` the Hilbert cycle-class
homomorphism `cycleClassHomToGroup` (62.6.8.1) from `FreeAbelianGroup (Hilb f r)`
to `group f r` is surjective. -/

/- Every relative `r`-cycle on `X / Spec R` lies in the image of
`cycleClassHom`. -/

end AlgebraicGeometry.RelativeCycle
