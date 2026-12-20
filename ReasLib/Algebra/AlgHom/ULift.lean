/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Equiv
public import ReasLib.Algebra.RingHom.ULift

@[expose] public section

/-!
# Universe lifts of algebra homomorphisms

This file provides both a one-sided codomain lift and a common-universe lift.
The latter includes the base-ring universe so that intermediate algebras do
not suffer a hidden universe restriction.
-/

universe u v w

namespace AlgHom

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- Lift only the codomain of an algebra homomorphism to a chosen universe. -/
noncomputable def uliftCodomain.{x} (f : A →ₐ[R] B) : A →ₐ[R] ULift.{x} B :=
  ULift.algEquiv.symm.toAlgHom.comp f

/-- Lift the source and target of an algebra homomorphism to the common
universe containing the base, source, and target. -/
noncomputable def uliftMap (f : A →ₐ[R] B) :
    ULift.{max u w} A →ₐ[R] ULift.{max u v} B :=
  f.uliftCodomain.comp ULift.algEquiv.toAlgHom

end AlgHom
