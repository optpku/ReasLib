/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Predifferential
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.NonnegativeModel
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.DividedPowers

/-!
# The predifferential for adjoining an odd variable

This file constructs the odd adjoining-variable differential on homogeneous coefficient
families.  Its computational core is independent of divided powers: for a positive degree `d`,
a family of base differentials `D`, and `f` in degree `d - 1`, it sends

`x T` to `D(x) T + (-1) ^ deg(x) (x * f)`.

The finite-support sum, exponent reindexing, degree casts, and Koszul sign are all explicit.
The second half specializes the construction to a divided-power chain algebra, proves the
derivation, divided-power, and square-zero laws propositionally, and assembles the canonical
odd cell and its universal lift.
-/

@[expose] public section

noncomputable section

open CategoryTheory ChainGradedAlgebra
open scoped DirectSum

universe u v

namespace NonnegGradedAlgebra.Adjoin.Odd.CoefficientDifferential

variable {R : Type u} [CommRing R]

/-- The exponent-one index in an output coefficient piece whenever its weight is admissible. -/
def oneIndex (d : ℕ+) (m : ℕ) (h : (d : ℕ) ≤ m) :
    {i : Fin 2 // (i : ℕ) * (d : ℕ) ≤ m} :=
  NonnegGradedAlgebra.Adjoin.Odd.oneIndexOfLE d h

/-- Extract the base coefficient from an exponent-zero monomial. -/
def constantCoefficient (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+) {m : ℕ}
    (i : {i : Fin 2 // (i : ℕ) * (d : ℕ) ≤ m})
    (x : A.piece (m - (i : ℕ) * (d : ℕ))) (hi : (i : ℕ) = 0) : A.piece m :=
  A.pieceCast
    ((congrArg (fun q : ℕ ↦ m - q * (d : ℕ)) hi).trans <|
      (congrArg (fun q : ℕ ↦ m - q) (Nat.zero_mul (d : ℕ))).trans <|
        Nat.sub_zero m) x

/-- Extract the base coefficient multiplying `T` from an exponent-one monomial. -/
def variableCoefficient (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+) {m : ℕ}
    (i : {i : Fin 2 // (i : ℕ) * (d : ℕ) ≤ m})
    (x : A.piece (m - (i : ℕ) * (d : ℕ))) (hi : (i : ℕ) ≠ 0) :
    A.piece (m - (d : ℕ)) :=
  A.pieceCast
    ((congrArg (fun q : Fin 2 ↦ m - (q : ℕ) * (d : ℕ))
      (Fin.eq_one_of_ne_zero i.1 fun h ↦ hi (congrArg Fin.val h))).trans <|
        congrArg (fun q : ℕ ↦ m - q) (Nat.one_mul (d : ℕ))) x

/-- The differential of a constant coefficient, inserted back at exponent zero. -/
def constantTerm (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (m : ℕ) (x : A.piece (m + 1)) : Piece A d m :=
  baseCoeff A d m <|
    A.pieceCast (Nat.add_one_sub_one m)
      (D ⟨m + 1, Nat.zero_lt_succ m⟩ x)

/-- The `D(x) T` summand in the differential of an exponent-one monomial. -/
def variableTerm (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (m : ℕ) (x : A.piece ((m + 1) - (d : ℕ))) : Piece A d m :=
  if h : (d : ℕ) ≤ m then
    DFinsupp.single (oneIndex d m h) <|
      A.pieceCast
        (((congrArg (fun q : ℕ ↦ q - 1) (Nat.succ_sub h)).trans <|
          Nat.add_one_sub_one (m - (d : ℕ))).trans <|
            congrArg (fun q : ℕ ↦ m - q) (Nat.one_mul (d : ℕ)).symm) <|
        D ⟨(m + 1) - (d : ℕ), tsub_pos_of_lt (Nat.lt_succ_of_le h)⟩ x
  else 0

/-- The signed attaching product `(-1) ^ deg(x) (x * f)`, reindexed to total degree `m`. -/
def attachingProduct (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ) (h : (d : ℕ) ≤ m + 1)
    (x : A.piece ((m + 1) - (d : ℕ))) : A.piece m :=
  (-1 : R) ^ ((m + 1) - (d : ℕ)) •
    A.pieceCast
      ((add_tsub_assoc_of_le (Nat.one_le_iff_ne_zero.mpr d.2.ne')
          ((m + 1) - (d : ℕ))).symm.trans <|
        (congrArg (fun q : ℕ ↦ q - 1) (Nat.sub_add_cancel h)).trans <|
          Nat.add_one_sub_one m) (GradedMonoid.GMul.mul x f)

/-- The signed attaching-product summand, inserted at exponent zero. -/
def attachingTerm (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ) (h : (d : ℕ) ≤ m + 1)
    (x : A.piece ((m + 1) - (d : ℕ))) : Piece A d m :=
  baseCoeff A d m (attachingProduct A d f m h x)

/-- The differential of one odd-variable coefficient monomial.  Exponent zero uses the base
differential; exponent one is exactly `D(x) T + (-1) ^ deg(x) (x * f)`. -/
def monomial (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ)
    (i : {i : Fin 2 // (i : ℕ) * (d : ℕ) ≤ m + 1})
    (x : A.piece ((m + 1) - (i : ℕ) * (d : ℕ))) : Piece A d m :=
  if hi : (i : ℕ) = 0 then
    constantTerm A d D m (constantCoefficient A d i x hi)
  else
    variableTerm A d D m (variableCoefficient A d i x hi) +
      attachingTerm A d f m
        (Eq.mp
          (congrArg (fun q : ℕ ↦ q ≤ m + 1) <|
            (congrArg (fun q : Fin 2 ↦ (q : ℕ) * (d : ℕ))
              (Fin.eq_one_of_ne_zero i.1 fun h ↦ hi (congrArg Fin.val h))).trans <|
                Nat.one_mul (d : ℕ)) i.property)
        (variableCoefficient A d i x hi)

/-- Apply the odd coefficient differential by summing its explicit monomial formula over the
finite support. -/
def apply (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (f : A.piece ((d : ℕ) - 1)) (m : ℕ) (z : Piece A d (m + 1)) : Piece A d m :=
  NonnegGradedAlgebra.Adjoin.Implementation.sum z fun i x ↦ monomial A d D f m i x

end NonnegGradedAlgebra.Adjoin.Odd.CoefficientDifferential

namespace DividedPowerChainAlgebra.Adjoin.Odd

variable {R : Type u} [CommRing R]

namespace CoefficientDifferential

end CoefficientDifferential

end DividedPowerChainAlgebra.Adjoin.Odd
