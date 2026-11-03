/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Envelope.Differential
public import ReasLib.RingTheory.DividedPowers.Envelope.Completion
public import ReasLib.RingTheory.AdicCompletion.PrincipalMaps
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

@[expose] public section

set_option backward.privateInPublic true

noncomputable section

open scoped TensorProduct
open KaehlerDifferential.DeRham

universe u

namespace DividedPowerEnvelope.Coordinates

variable {A ι : Type u} [CommRing A] {I : Ideal A} {γ : DividedPowers I}
variable {J : Ideal (MvPolynomial ι A)}
variable {hIJ : Ideal.map (algebraMap A (MvPolynomial ι A)) I ≤ J}
variable (E : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial ι A)) J hIJ)

/-- The polynomial algebra action selected by an explicit envelope. -/
@[implicit_reducible] def polynomialAlgebra : Algebra (MvPolynomial ι A) E.D := E.toD.toAlgebra

/-- The coefficient algebra action on an explicit polynomial envelope. -/
@[implicit_reducible] def baseAlgebra : Algebra A E.D :=
  (E.toD.comp (algebraMap A (MvPolynomial ι A))).toAlgebra

/-- The coefficient action factors through the polynomial algebra. -/
@[implicit_reducible] def baseTower :
    -- Local instance justification (noncanonical choice): E.toD selects the polynomial action in this tower.
    letI := polynomialAlgebra E
    -- Local instance justification (noncanonical choice): the composite E.toD selects the coefficient action in this tower.
    letI := baseAlgebra E
    IsScalarTower A (MvPolynomial ι A) E.D :=
  -- Local instance justification (noncanonical choice): E.toD selects the polynomial action in this tower.
  letI := polynomialAlgebra E
  -- Local instance justification (noncanonical choice): the composite E.toD selects the coefficient action in this tower.
  letI := baseAlgebra E
  IsScalarTower.of_algebraMap_eq' rfl

/-- Relative divided-power one-forms of a polynomial envelope. -/
abbrev forms :=
  dividedPowerDifferential (E.toD.comp (algebraMap A (MvPolynomial ι A))) E.D.dividedPowers

/-- Polynomial differential coordinates for the algebra selected by its canonical ring map. -/
private def polynomialBasis :
    -- Local instance justification (defeq pin): use the ring-map-selected polynomial algebra appearing in the envelope differential comparison.
    letI : Algebra A (MvPolynomial ι A) := (algebraMap A (MvPolynomial ι A)).toAlgebra
    Module.Basis ι (MvPolynomial ι A) (KaehlerDifferential A (MvPolynomial ι A)) :=
  Eq.ndrec (motive := fun alg : Algebra A (MvPolynomial ι A) ↦
      -- Local instance justification (defeq pin): transport the basis along the equality of the polynomial algebra records inside the dependent motive.
      letI := alg
      Module.Basis ι (MvPolynomial ι A) (KaehlerDifferential A (MvPolynomial ι A)))
    (KaehlerDifferential.mvPolynomialBasis A ι) toAlgebra_algebraMap.symm

/-- The principal-adic completion of the envelope ring. -/
abbrev completedRing (p : ℕ) := AdicCompletion (AdicCompletion.principalIdeal E.D p) E.D

/-- Completed relative forms of the uncompleted envelope. -/
abbrev completedForms (p : ℕ) :=
  AdicCompletion (AdicCompletion.principalIdeal E.D p) (forms E)

/-- The differential of a polynomial variable in the completed envelope forms. -/
def dX (p : ℕ) (i : ι) : completedForms E p :=
  AdicCompletion.of (AdicCompletion.principalIdeal E.D p) (forms E)
    (dividedPowerDifferentialDerivation
      (E.toD.comp (algebraMap A (MvPolynomial ι A))) E.D.dividedPowers
      (E.toD (MvPolynomial.X i)))

variable (p : ℕ) [Fact p.Prime]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)

/-- The base map to the completed envelope. -/
def completedBaseMap : A →+* completedRing E p :=
  (algebraMap E.D (completedRing E p)).comp
    (E.toD.comp (algebraMap A (MvPolynomial ι A)))

/-- The coefficient algebra action on the completed envelope. -/
@[implicit_reducible] def completedBaseAlgebra : Algebra A (completedRing E p) :=
  (completedBaseMap E p).toAlgebra

end DividedPowerEnvelope.Coordinates
