/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.LocalRing.ResidueField.Compatible
public import ReasLib.RingTheory.RingHom.Local.Map

@[expose] public section

/-!
# Residue-compatible local algebra homomorphisms

Mathlib owns the canonical residue-field map induced by a local homomorphism,
and `AlgHom.Local` owns an explicit local algebra map.  This leaf supplies the
additional datum needed when a particular residue-field map is prescribed:
the commutative square with the two residue maps.  It does not choose a map
from an existence theorem and does not register any global instances.
-/

universe u v w x y

namespace AlgHom.Local

open IsLocalRing

section ResidueFieldMap

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommSemiring R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]
variable [IsLocalRing A] [IsLocalRing B]

/-- The canonical residue-field map induced by an explicit local algebra map.
The localness proof is carried by `f`, so users do not need to
install a noncanonical `IsLocalHom` instance merely to use Mathlib's map. -/
noncomputable def residueFieldMap
    (f : AlgHom.Local (R := R) (A := A) (B := B)) :
    ResidueField A →+* ResidueField B :=
  @ResidueField.map A B _ _ _ _ f.hom.toRingHom f.isLocal

end ResidueFieldMap

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]
variable [IsLocalRing A] [IsLocalRing B]

/-- An explicit local `R`-algebra map together with a specified map of residue
fields compatible with the two residue maps. -/
structure ResidueCompatible (τ : ResidueField A →+* ResidueField B)
    extends toLocal : AlgHom.Local (R := R) (A := A) (B := B) where
  /-- The residue-field square associated to the local algebra map commutes. -/
  comm :
    (residue B).comp toLocal.hom.toRingHom =
      τ.comp (residue A)

/-- The explicit local algebra map underlying a residue-compatible map. -/
add_decl_doc ResidueCompatible.toLocal

namespace ResidueCompatible

/-- Build a residue-compatible local algebra map from an explicit local map
and its residue-field commutative square. -/
def of (f : AlgHom.Local (R := R) (A := A) (B := B))
    (τ : ResidueField A →+* ResidueField B)
    (comm :
      (residue B).comp f.hom.toRingHom =
        τ.comp (residue A)) :
    ResidueCompatible (R := R) (A := A) (B := B) τ :=
  { toLocal := f
    comm := comm }

/-- Transport a residue-compatible local algebra map when the prescribed
residue-field map is replaced by an equal map.  The transport is
confined to this API, so downstream statements need not expose dependent
casts. -/
def reindex
    {τ υ : ResidueField A →+* ResidueField B}
    (f : ResidueCompatible (R := R) (A := A) (B := B) τ)
    (h : τ = υ) :
    ResidueCompatible (R := R) (A := A) (B := B) υ :=
  h ▸ f

section Cospan

variable {R : Type u} {S : Type v} {A : Type w} {B : Type x}
variable [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [Algebra R S] [Algebra R A] [Algebra S B] [Algebra R B]
variable [IsScalarTower R S B]
variable [IsLocalRing R] [IsLocalRing S] [IsLocalRing A] [IsLocalRing B]
variable [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap R A)]
variable [IsLocalHom (algebraMap S B)]

end Cospan

end ResidueCompatible

namespace ResidueCompatible

section RestrictScalars

variable {R : Type u} {S : Type v} {A : Type w} {B : Type x}
variable [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [Algebra R S] [Algebra S A] [Algebra S B]
variable [Algebra R A] [Algebra R B]
variable [IsScalarTower R S A] [IsScalarTower R S B]
variable [IsLocalRing A] [IsLocalRing B]

end RestrictScalars

section Composition

variable {R : Type u} {A : Type v} {B : Type w} {C : Type x}
variable [CommRing R] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra R A] [Algebra R B] [Algebra R C]
variable [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]

end Composition

section RestrictScalarsComposition

variable {R : Type u} {S : Type v} {A : Type w} {B : Type x} {C : Type y}
variable [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra R S] [Algebra R A] [Algebra R B] [Algebra R C]
variable [Algebra S B] [Algebra S C]
variable [IsScalarTower R S B] [IsScalarTower R S C]
variable [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]

end RestrictScalarsComposition

end ResidueCompatible

end AlgHom.Local
