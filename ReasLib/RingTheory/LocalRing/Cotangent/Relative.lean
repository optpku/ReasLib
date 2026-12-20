/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import ReasLib.RingTheory.LocalRing.Cotangent.Surjective

/-!
# Relative cotangent spaces of local algebras

For a local homomorphism of local rings `R → S`, the relative cotangent space of `S` over
`R` is the `ResidueField S`-vector space obtained by quotienting `CotangentSpace S` by the
residue span of `Ideal.map (algebraMap R S) (maximalIdeal R)`. This recovers
`maximalIdeal S ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) ⊔ maximalIdeal S ^ 2)`.
-/

@[expose] public section

universe u v w

open IsLocalRing

namespace IsLocalRing

/-- The ideal `Ideal.map (algebraMap R S) (maximalIdeal R) ⊔ maximalIdeal S ^ 2`. -/
def relativeCotangentDenom (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] : Ideal S :=
  (maximalIdeal R).map (algebraMap R S) ⊔ maximalIdeal S ^ 2

noncomputable section

/-- The `ResidueField S`-span of the image of `Ideal.map (algebraMap R S) (maximalIdeal R)`
in `CotangentSpace S`. -/
def relativeCotangentSpan (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] :
    Submodule (ResidueField S) (CotangentSpace S) :=
  Submodule.span (ResidueField S)
    (Set.range fun x : (maximalIdeal R).map (algebraMap R S) ↦
      (maximalIdeal S).toCotangent ⟨x.1, map_maximalIdeal_le (algebraMap R S) x.2⟩)

/-- The relative cotangent space of `S` over `R`, as a `ResidueField S`-vector space. -/
abbrev RelativeCotangentSpace (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] : Type v :=
  CotangentSpace S ⧸ relativeCotangentSpan R S

namespace CotangentSpace

end CotangentSpace

namespace RelativeCotangentSpace

/-- The class of an element of `maximalIdeal S` in the relative cotangent space. -/
def mk (R : Type u) (S : Type v) [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] (x : maximalIdeal S) :
    RelativeCotangentSpace R S :=
  Submodule.Quotient.mk ((maximalIdeal S).toCotangent x)

end RelativeCotangentSpace

end

end IsLocalRing
