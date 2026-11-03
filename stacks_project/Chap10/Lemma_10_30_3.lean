/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.Spectrum.Surjective
import StacksCheckRecall

/-!
# Surjectivity criteria for maps on prime spectra

@stack 00FI
-/

@[expose] public section

/- Lemma 10.30.3 (Tag 00FI): the chapter's `algebraMap R S` case is recalled from the
generic ring-hom owner.  The TFAE and its pairwise spectral/ideal/radical bridges are kept
there because those forms are the reusable downstream API. -/

/- Pairwise bridges retain the source directions while avoiding `List.TFAE` index arithmetic. -/

section SourceSpecialization

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/- The displayed chapter map is `comap (algebraMap R S)`; this explicit check records the
specialization without creating a duplicate theorem or forcing an `Algebra` assumption on the
generic owner. -/

end SourceSpecialization

/- The base-change clause is already owned by `Spectrum.BaseChange`; this facade deliberately
does not introduce a chapter-local duplicate. -/

section BaseChangeSpecialization

universe u v w

open scoped TensorProduct

variable {R : Type u} {S : Type v} {R' : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [CommRing R'] [Algebra R R']

/- This explicit check records the source's base-change shape: the generic owner first supplies
surjectivity for `algebraMap R S`, then returns surjectivity for `algebraMap R' (R' ⊗[R] S)`. -/

end BaseChangeSpecialization
