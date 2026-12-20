/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Topologically finite type algebras and homomorphisms

An algebra `A` over `R` is topologically of finite type if some polynomial algebra
`MvPolynomial (Fin n) R` admits an `R`-algebra map to `A` with dense range.
Equivalently, finitely many elements generate a dense `R`-subalgebra of `A`.

For a ring homomorphism, the condition uses the algebra structure it induces
on the target. For an algebra homomorphism, it is the condition on the
underlying ring homomorphism.
-/

@[expose] public section

universe u v w

variable (R : Type u) (A : Type v)

/-- An algebra is topologically of finite type when a finite-variable polynomial
algebra maps densely into it. -/
class Algebra.TopologicallyOfFiniteType [CommRing R] [CommRing A] [Algebra R A]
    [TopologicalSpace A] : Prop where
  /-- A finite-variable polynomial algebra map with dense range exists. -/
  out : ∃ (n : ℕ) (f : MvPolynomial (Fin n) R →ₐ[R] A), DenseRange f

namespace Algebra
namespace TopologicallyOfFiniteType

variable {R A}
variable [CommRing R] [CommRing A] [Algebra R A] [TopologicalSpace A]

end TopologicallyOfFiniteType
end Algebra

namespace RingHom

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [TopologicalSpace B]

/-- A ring homomorphism is topologically of finite type when its target is so over its source. -/
def TopologicallyOfFiniteType (f : A →+* B) : Prop :=
  @Algebra.TopologicallyOfFiniteType A B _ _ f.toAlgebra _

end RingHom

namespace AlgHom

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B] [TopologicalSpace B]

/-- An algebra homomorphism is topologically of finite type when its underlying ring map is. -/
def TopologicallyOfFiniteType (f : A →ₐ[R] B) : Prop :=
  f.toRingHom.TopologicallyOfFiniteType

end AlgHom
