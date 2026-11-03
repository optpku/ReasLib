/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flatness.FiberBasis
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CommRingCat

universe u v

/- Lemma 38.10.1 (1): over a local ring, a finite module over a finitely presented flat
algebra with geometrically integral fibres admits a finite free map inducing an isomorphism
on the fibre over the extended maximal ideal. -/

/- Lemma 38.10.1 (2): for a finite free map inducing an isomorphism on the fibre over the
extended maximal ideal, flatness at a prime over the maximal ideal is equivalent to the four
universal-injectivity, injectivity, and localized map criteria with flat localized cokernel. -/

