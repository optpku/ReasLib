/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.FieldTheory.Finite.ArithmeticFrobenius
public import Mathlib.Algebra.Field.ULift
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import ReasLib.Topology.Algebra.Category.ProfiniteGrp.HatZ

/-!
# The profinite Galois group of a finite field

The completed integer map sends one to arithmetic Frobenius. Its reverse map
reads Frobenius exponents on the finite extensions of the given base field.
Both functions are specified data, independently of the inverse-law proofs.
-/

@[expose] public section

open CategoryTheory
noncomputable section
open ProfiniteGrp (integerGroup hatZ)
universe u

namespace FiniteField.ProfiniteGalois

variable (k : Type u) [Field k] [Finite k]

/-- The algebraic closure of a finite field is a Galois extension. -/
instance algebraicClosure_isGalois : IsGalois k (AlgebraicClosure k) := ⟨⟩

/-- One finite integer quotient. -/
abbrev IntegerQuotient (H : FiniteIndexNormalSubgroup integerGroup.{u}) :=
  integerGroup.{u} ⧸ H.toSubgroup

/-- The testing extension has the degree of the specified finite quotient. -/
abbrev testField (H : FiniteIndexNormalSubgroup integerGroup.{u}) : Type u :=
  letI : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  ULift.{u} (FiniteField.Extension k (ringChar k) H.toSubgroup.index)

/-- The test field carries the native finite-extension scalar map from `k`. -/
instance testField_algebra (H : FiniteIndexNormalSubgroup integerGroup.{u}) :
    Algebra k (testField k H) := by
  letI : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  letI : NeZero H.toSubgroup.index := ⟨H.toSubgroup.index_ne_zero_of_finite⟩
  exact inferInstanceAs
    (Algebra k (ULift.{u} (FiniteField.Extension k (ringChar k) H.toSubgroup.index)))

/-- A native algebraic-embedding construction gives the test field in the algebraic closure. -/
def testEmbedding (H : FiniteIndexNormalSubgroup integerGroup.{u}) :
    testField k H →ₐ[k] AlgebraicClosure k := by
  letI : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  letI : NeZero H.toSubgroup.index := ⟨H.toSubgroup.index_ne_zero_of_finite⟩
  exact IsAlgClosed.lift

/-- Read the unique arithmetic-Frobenius exponent on the embedded finite extension.
The finite product also handles the trivial quotient, whose only coordinate is one. -/
def degreeCoordinate (H : FiniteIndexNormalSubgroup integerGroup.{u})
    (σ : Gal(AlgebraicClosure k/k)) : IntegerQuotient H := by
  classical
  letI : Fintype k := Fintype.ofFinite k
  exact ∏ j : Fin H.toSubgroup.index,
    if σ.toAlgHom.comp (testEmbedding k H) =
        (arithmeticFrobenius k ^ j.val).toAlgHom.comp (testEmbedding k H)
    then QuotientGroup.mk (Multiplicative.ofAdd (ULift.up (j.val : ℤ)))
    else 1

end FiniteField.ProfiniteGalois
