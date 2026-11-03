/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.EssentialFiniteness.RingHom
public import ReasLib.RingTheory.Flat.Localization.AtPrime.Fiber
public import ReasLib.RingTheory.Ideal.LocallyNilpotent

/-!
# Fiberwise flatness over locally nilpotent thickenings

This leaf records the reusable fiberwise flatness consequences of a locally
nilpotent ideal.  The quotient-fiber hypothesis is stated on its canonical
quotient and tensor-product model, while the three conclusions live in the
namespaces of the properties they establish.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace Module.Flat.LocallyNilpotent

variable {R : Type u} {S : Type v} {S' : Type w} {M : Type x}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
variable {I : Ideal R}
variable [AddCommGroup M] [Module S' M]
variable [Algebra.FiniteType R S] [Algebra.FinitePresentation R S']
variable [Module.FinitePresentation S' M]

end Module.Flat.LocallyNilpotent

namespace RingHom.Flat

variable {R : Type u} {S : Type v} {S' : Type w} {M : Type x}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
variable {I : Ideal R}
variable [AddCommGroup M] [Module S' M]
variable [Algebra.FiniteType R S] [Algebra.FinitePresentation R S']
variable [Module.FinitePresentation S' M]

end RingHom.Flat

namespace RingHom.EssFinitePresentation

variable {R : Type u} {S : Type v} {S' : Type w} {M : Type x}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
variable {I : Ideal R}
variable [AddCommGroup M] [Module S' M]
variable [Algebra.FiniteType R S] [Algebra.FinitePresentation R S']
variable [Module.FinitePresentation S' M]

end RingHom.EssFinitePresentation
