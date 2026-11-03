/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.SpectralSequence
public import ReasLib.RingTheory.Spectrum.Prime.ZeroLocus
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 47.9.6 (1): for finitely generated ideals `I` and `J`, the intersection of their
zero loci is the zero locus of `I ⊔ J`. -/
@[stacks 0BJC] #check
  (show ∀ {A : Type u} [CommRing A] (I J : Ideal A),
      PrimeSpectrum.zeroLocus I ∩ PrimeSpectrum.zeroLocus J =
        PrimeSpectrum.zeroLocus ((I ⊔ J : Ideal A) : Set A) from
    fun I J => (PrimeSpectrum.zeroLocus_sup I J).symm)

/- Lemma 47.9.6 (2): the comparison from applying support in `I` and then in `J` to support
in `I ⊔ J` is an isomorphism. -/

/- Lemma 47.9.6 (3): every bounded-below derived module admits the Grothendieck spectral
sequence for successive support in `I` and `J`, abutting to support in `I ⊔ J`. -/

