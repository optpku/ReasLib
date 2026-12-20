/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Tensor powers of multivariate polynomial algebras

The tensor power in degree `n` has one copy of the polynomial algebra in
each of the `n + 1` slots. A family of algebra maps from these copies to
a common commutative algebra induces a map that multiplies their values
on pure tensors.

The module uses this construction to reindex the slots and to apply a
single polynomial presentation to all factors. It also defines the
difference between a variable in slot zero and its copy in a later slot.
-/

@[expose] public section

universe u

namespace MvPolynomial.TensorPower

variable (A : Type u) [CommRing A] (ι : Type u)

/-- The tensor product of the polynomial algebra with one factor for each slot. -/
abbrev carrier (n : ℕ) := PiTensorProduct A (fun _ : Fin (n + 1) ↦ MvPolynomial ι A)

/-- The inclusion of a polynomial factor in its designated tensor slot. -/
noncomputable def slot (n : ℕ) (j : Fin (n + 1)) :
    MvPolynomial ι A →ₐ[A] carrier A ι n :=
  PiTensorProduct.singleAlgHom (R := A) (A := fun _ : Fin (n + 1) ↦ MvPolynomial ι A) j

/-- The multiplicative multilinear map underlying evaluation of all tensor factors. -/
noncomputable def liftMap {R : Type u} [CommRing R] [Algebra A R]
    (n : ℕ) (f : Fin (n + 1) → MvPolynomial ι A →ₐ[A] R) :
    MultilinearMap A (fun _ : Fin (n + 1) ↦ MvPolynomial ι A) R :=
  (MultilinearMap.mkPiAlgebra A (Fin (n + 1)) R).compLinearMap (fun j ↦ (f j).toLinearMap)

/-- The evaluation multilinear map preserves the tensor unit. -/
theorem liftSlots_one {R : Type u} [CommRing R] [Algebra A R]
    (n : ℕ) (f : Fin (n + 1) → MvPolynomial ι A →ₐ[A] R) :
    liftMap A ι n f 1 = 1 := by simp [liftMap]

/-- The evaluation multilinear map preserves multiplication of pure tensors. -/
theorem liftSlots_mul {R : Type u} [CommRing R] [Algebra A R]
    (n : ℕ) (f : Fin (n + 1) → MvPolynomial ι A →ₐ[A] R)
    (x y : Fin (n + 1) → MvPolynomial ι A) :
    liftMap A ι n f (x * y) = liftMap A ι n f x * liftMap A ι n f y := by
  simp [liftMap, Finset.prod_mul_distrib]

/-- Evaluate the tensor product using one specified algebra homomorphism per slot. -/
noncomputable def liftSlots {R : Type u} [CommRing R] [Algebra A R]
    (n : ℕ) (f : Fin (n + 1) → MvPolynomial ι A →ₐ[A] R) : carrier A ι n →ₐ[A] R :=
  PiTensorProduct.liftAlgHom (liftMap A ι n f) (liftSlots_one A ι n f)
    (liftSlots_mul A ι n f)

/-- Reindex tensor factors along a map of slots. -/
noncomputable def reindex (n m : ℕ) (σ : Fin (n + 1) → Fin (m + 1)) :
    carrier A ι n →ₐ[A] carrier A ι m :=
  liftSlots A ι n (fun j ↦ slot A ι m (σ j))

/-- Map every factor through the same polynomial presentation. -/
noncomputable def diagonal {R : Type u} [CommRing R] [Algebra A R]
    (π : MvPolynomial ι A →ₐ[A] R) (n : ℕ) : carrier A ι n →ₐ[A] R :=
  liftSlots A ι n (fun _ ↦ π)

/-- The zeroth polynomial coordinate minus its copy in a positive slot. -/
noncomputable def difference {n : ℕ} (i : ι) (j : Fin n) : carrier A ι n :=
  slot A ι n 0 (MvPolynomial.X i) - slot A ι n j.succ (MvPolynomial.X i)

end MvPolynomial.TensorPower
