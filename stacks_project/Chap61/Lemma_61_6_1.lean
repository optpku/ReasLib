/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.IndZariski.ConnectedComponents
import StacksCheckRecall

@[expose] public section

universe u

open PrimeSpectrum

/- Lemma 61.6.1: for a ring `A` and a closed subset `T` of
`ConnectedComponents (PrimeSpectrum A)`, there exists a surjective
ind-Zariski ring map `f : A →+* B` such that `PrimeSpectrum.comap f` is a
homeomorphism onto the inverse image `ConnectedComponents.mk ⁻¹' T` in
`PrimeSpectrum A`. Surjectivity of the ring homomorphism makes its `comap` a
closed embedding, hence a homeomorphism onto its image. -/

