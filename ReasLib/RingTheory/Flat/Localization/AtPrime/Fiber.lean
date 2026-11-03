/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Flat.Localization.AtPrime
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal
public import ReasLib.RingTheory.RingHom.Flat.FaithfullyFlat

/-!
# Fiberwise Flatness at Prime Localizations

This leaf packages the prime-local fiber arguments used to turn a nontrivial
residue-field fiber into faithful flatness of a localized module, and then
into flatness of the corresponding localized algebra map.  The basic
prime-local flatness predicates remain in `Flat.Localization.AtPrime`; this
child records the additional fiber hypothesis.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace IsLocalRing.ResidueField

variable {A : Type u} [CommRing A] [IsLocalRing A]
variable {N : Type v} [AddCommGroup N] [Module A N]

end IsLocalRing.ResidueField

namespace LocalizedModule.AtPrime

variable {A : Type u} [CommRing A]
variable {N : Type v} [AddCommGroup N] [Module A N]

end LocalizedModule.AtPrime

namespace Module.FaithfullyFlat

variable {A : Type u} [CommRing A]
variable {N : Type v} [AddCommGroup N] [Module A N]

end Module.FaithfullyFlat

namespace RingHom.Flat

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

variable {S' : Type w} {M' : Type x}
variable [CommRing S'] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
variable [AddCommGroup M'] [Module S' M']

end RingHom.Flat
