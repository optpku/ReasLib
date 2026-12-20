/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Category.Factorisation
public import ReasLib.Algebra.RingHom.ULift

@[expose] public section

/-!
# Factorisations of ring homomorphisms

This is the map-facing, cross-universe view of mathlib's categorical
`CategoryTheory.Factorisation`.
-/

open CategoryTheory

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- A categorical factorisation of a ring homomorphism, with only its
source and target lifted to a common universe. -/
@[stacks 0BJ7 "ring-homomorphism factorisation"]
abbrev Factorisation (f : R →+* S) :=
  CategoryTheory.Factorisation (CommRingCat.ofHom f.ulift.{v, u})

namespace Factorisation

variable {f : R →+* S}

/-- The map from the source to the midpoint of a ring-homomorphism
factorisation. -/
@[stacks 0BJ7 "factorisation map from the unlifted source"]
noncomputable def fromSource (F : f.Factorisation) : R →+* F.mid :=
  F.ι.hom.comp
    (ULift.ringEquiv.symm : R ≃+* ULift.{v} R).toRingHom

/-- The map from the midpoint to the original, unlifted target. -/
@[stacks 0BJ7 "factorisation map to the unlifted target"]
noncomputable def toTarget (F : f.Factorisation) : F.mid →+* S :=
  (ULift.ringEquiv : ULift.{u} S ≃+* S).toRingHom.comp F.π.hom

end Factorisation

end RingHom
