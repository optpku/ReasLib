/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import ReasLib.FieldTheory.Separable.Generated.Properties
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Sections of residue maps

A residue section is the concrete coefficient-field map used in equal-characteristic local
algebra.  This leaf also records compatibility under a local homomorphism, without introducing a
second residue-field algebra instance.

@stack 09EZ
-/

open IsLocalRing

universe u v

namespace IsLocalRing.ResidueField

/-- A ring-theoretic section of the residue map of a local ring. -/
@[stacks 09EZ "residue-map section"]
structure Section (A : Type u) [CommRing A] [IsLocalRing A] where
  /-- The map from the residue field back to the local ring. -/
  toRingHom : ResidueField A →+* A
  /-- Composing the section with the residue map is the identity. -/
  residue_comp : (residue A).comp toRingHom = RingHom.id (ResidueField A)

namespace Section

section Basic

variable {A : Type u} [CommRing A] [IsLocalRing A]

-- Proof strategy: return the structure field `σ.residue_comp`.

-- Proof strategy: cases on `σ` and `τ`, use `h` on the only data field, and discharge the
-- remaining section-law fields by proof irrelevance.

-- Proof strategy: unpack a section to its underlying ring homomorphism and `spec`; conversely,
-- construct `Section.mk` from the displayed map and equation.

-- Proof strategy: install the canonical `ZMod p`-algebra structures on `A` and `ResidueField A`.
-- Separability of the residue field over the prime field gives formal smoothness.  Apply
-- `Algebra.FormallySmooth.liftOfSurjective` to the surjective residue map; its kernel is the
-- nilpotent maximal ideal by `ker_residue`.  Package the lifted ring hom and
-- `comp_liftOfSurjective` as a `Section`.

end Basic

section Compatible

variable {A : Type u} {A' : Type v}
variable [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A']

/-- Two residue sections are compatible with a local ring homomorphism when the induced square on
the rings and their residue fields commutes. -/
@[stacks 09EZ "compatible residue-map sections"]
noncomputable def Compatible (f : A →+* A') [IsLocalHom f]
    (σ : Section A) (σ' : Section A') : Prop :=
  σ'.toRingHom.comp (ResidueField.map f) = f.comp σ.toRingHom

-- Proof strategy: unfold `Compatible`; the right-hand equation is its defining proposition.

variable [Algebra A A'] [IsLocalHom (algebraMap A A')]

-- Proof strategy: give `A'` the theorem-local `ResidueField A`-algebra structure induced by
-- `(algebraMap A A').comp σ.toRingHom`, while retaining the canonical residue-field algebra on
-- `ResidueField A'`.  Regard `residue A'` as an algebra hom, use separability to obtain formal
-- smoothness, and lift the identity across its surjective map with nilpotent kernel.  The lift law
-- gives the target section equation, and its `AlgHom.commutes` law is exactly `Compatible`.

-- Proof strategy: apply `exists_compatible_of_isNilpotent_maximalIdeal h_target σ`; the source
-- nilpotence hypothesis is retained because it belongs to the textbook setup but is not needed
-- once the source section `σ` has already been supplied.

end Compatible

end Section

end IsLocalRing.ResidueField
