/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Extension.Generators
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
public import ReasLib.RingTheory.RingHom.SquareZero.Solution
public import ReasLib.RingTheory.Extension.Cotangent.ExtOne

/-!
# Square-zero algebra extensions with specified coefficients

Geometric square-zero extensions determine classes in the cotangent cokernel.
Conversely, a conormal map is realized by its graph-ideal pushout.
-/

@[expose] public section
noncomputable section
universe u
open Algebra Algebra.Generators Algebra.Extension TrivSqZeroExt
namespace Algebra
variable (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup N] [Module B N]

/-- A geometric square-zero `A`-algebra extension `0 → N → C → B → 0`. -/
structure SquareZeroAlgExtension where
  /-- The middle ring of the extension. -/
  carrier : Type u
  /-- Commutative ring structure on the middle term. -/
  [commRing : CommRing carrier]
  /-- The structure map `A → carrier`. -/
  [algebra : Algebra A carrier]
  /-- The square-zero surjection onto `B`. -/
  toB : carrier →ₐ[A] B
  /-- The projection is a square-zero extension. -/
  [isSquareZero : toB.toRingHom.IsSquareZeroExtension]
  /-- `B`-linear identification of the conormal of the kernel with `N`. -/
  kernelEquiv : Ideal.Cotangent (RingHom.ker toB.toRingHom) ≃ₗ[B] N

namespace SquareZeroAlgExtension

variable {A B N}

/-- Assemble a square-zero algebra extension from a middle ring, a square-zero
surjection onto `B`, and a kernel identification. -/
def of {C : Type u} [CommRing C] [Algebra A C] (toB : C →ₐ[A] B)
    [hsq : toB.toRingHom.IsSquareZeroExtension]
    (kernelEquiv : Ideal.Cotangent (RingHom.ker toB.toRingHom) ≃ₗ[B] N) :
    SquareZeroAlgExtension A B N where
  carrier := C
  commRing := inferInstance
  algebra := inferInstance
  toB := toB
  isSquareZero := hsq
  kernelEquiv := kernelEquiv

/-- The middle ring of `of` is the supplied carrier. -/
theorem of_carrier {C : Type u} [CommRing C] [Algebra A C] (toB : C →ₐ[A] B)
    [toB.toRingHom.IsSquareZeroExtension]
    (kernelEquiv : Ideal.Cotangent (RingHom.ker toB.toRingHom) ≃ₗ[B] N) :
    (of toB kernelEquiv).carrier = C := rfl

/-- The projection of `of` is the supplied algebra map. -/
theorem of_toB {C : Type u} [CommRing C] [Algebra A C] (toB : C →ₐ[A] B)
    [toB.toRingHom.IsSquareZeroExtension]
    (kernelEquiv : Ideal.Cotangent (RingHom.ker toB.toRingHom) ≃ₗ[B] N) :
    (of toB kernelEquiv).toB = toB := rfl

private def ofHomGraph (f : (Generators.self A B).toExtension.Cotangent →ₗ[B] N) :
    Set (TrivSqZeroExt (Generators.self A B).toExtension.Ring N) :=
  Set.range fun x : (Generators.self A B).toExtension.ker ↦
    (inl x.1 : TrivSqZeroExt (Generators.self A B).toExtension.Ring N) -
      inr (f (Cotangent.mk x))

private theorem mem_ofHomGraph (f : (Generators.self A B).toExtension.Cotangent →ₗ[B] N)
    (z : TrivSqZeroExt (Generators.self A B).toExtension.Ring N) :
    z ∈ ofHomGraph f ↔ ∃ x : (Generators.self A B).toExtension.ker,
      z = inl x.1 - inr (f (Cotangent.mk x)) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩

end SquareZeroAlgExtension
end Algebra
