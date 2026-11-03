/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Galois.IntegralClosure.Tower
public import ReasLib.RingTheory.Invariant.ResidueField

@[expose] public section

/-!
# Residue fields in towers of Galois integral closures

This file packages the residue-field map induced by an integral-closure tower and its
compatibility with Galois restriction.  The pair-dependent residue-field algebra structures stay
scoped in theorem results.

@stack 0BU7
-/

open scoped Pointwise

universe u v w z

namespace integralClosure.Tower

section Map

variable {A : Type u} {K : Type v} {L : Type w} {M : Type z}
variable [CommRing A] [Field K] [Algebra A K]
variable [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [Normal K L]
variable [Field M] [Algebra L M] [Algebra K M] [Algebra A M]
  [IsScalarTower K L M] [IsScalarTower A K M] [IsScalarTower A L M]

end Map

section Contraction

variable {A : Type u} {L : Type v} {M : Type w}
variable [CommRing A] [Field L] [Algebra A L]
variable [Field M] [Algebra L M] [Algebra A M] [IsScalarTower A L M]

end Contraction

section Action

variable {A : Type u} {K : Type v} {L : Type w} {M : Type z}
variable [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsGalois K L]
variable [Field M] [Algebra L M] [Algebra K M] [Algebra A M]
  [IsScalarTower K L M] [IsScalarTower A K M] [IsScalarTower A L M] [IsGalois K M]

end Action

end integralClosure.Tower
