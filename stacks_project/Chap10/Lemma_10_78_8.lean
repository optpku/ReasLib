/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.Semilocal.Basis
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.78.8: bases inside a generating submodule

The reusable Jacobson-quotient and product-of-fields interfaces live in
`ReasLib`; this chapter file records the source-facing specialization.

@stack 03C1
-/

universe u v w

open IsLocalRing

section

variable {R : Type u} {S : Type v} {M : Type w}
variable [CommRing R] [IsLocalRing R] [Infinite (IsLocalRing.ResidueField R)]
variable [CommRing S] [Algebra R S] [Finite (MaximalSpectrum S)]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
variable [Module.Free S M] [Module.Finite S M]

/- Lemma 10.78.8, tag `03C1`: if `N` generates `M` over `S`, then `N` contains an `S`-basis of
`M`, under the local, infinite-residue-field, and Jacobson-radical hypotheses. -/

end
