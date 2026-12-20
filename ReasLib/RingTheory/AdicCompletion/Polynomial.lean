/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.AdicCompletion.LimitTopology
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Adic restricted power series

For an ideal `I` of a commutative ring `A`, the restricted power series ring in
variables indexed by `σ` is the completion of `MvPolynomial σ A` at the extension
of `I`. At stage `n`, its canonical projection takes values in polynomials over
`A ⧸ I ^ n`. Compatibility of a family of such polynomials means that reducing
coefficients from stage `n` to any earlier stage recovers the polynomial there.

The module also defines the extension of `I` to the completed ring and equips
the ring with an inverse-limit topology via a separate definition.
-/

@[expose] public section

noncomputable section

universe u v

/-- The restricted power series ring is realized as the adic completion of the polynomial
ring along the extended coefficient ideal. -/
abbrev IAdicRestrictedPowerSeries {A : Type u} [CommRing A] (σ : Type v) (I : Ideal A) : Type (max u v) :=
  AdicCompletion (I.map (algebraMap A (MvPolynomial σ A))) (MvPolynomial σ A)

namespace IAdicRestrictedPowerSeries

variable {A : Type u} [CommRing A] (σ : Type v) (I : Ideal A)

/-- The coefficient ideal extended to the adic completion of the polynomial ring. -/
def extendedIdeal : Ideal (IAdicRestrictedPowerSeries σ I) :=
  Ideal.map (algebraMap (MvPolynomial σ A) (IAdicRestrictedPowerSeries σ I))
    (I.map (algebraMap A (MvPolynomial σ A)))

/-- The canonical algebra map to polynomials with coefficients reduced modulo `I ^ n`. -/
def stageHom (n : ℕ) : IAdicRestrictedPowerSeries σ I →ₐ[A] MvPolynomial σ (A ⧸ I ^ n) :=
  (MvPolynomial.quotientEquivQuotientMvPolynomial (I ^ n)).symm.toAlgHom.comp
    ((Ideal.quotientEquivAlgOfEq A
        (Ideal.map_pow (algebraMap A (MvPolynomial σ A)) I n).symm).toAlgHom.comp
      ((AdicCompletion.evalₐ (I.map (algebraMap A (MvPolynomial σ A))) n).restrictScalars A))

/-- A family of polynomial stages is compatible if all coefficient-reduction maps agree. -/
def CompatibleStages (family : (n : ℕ) → MvPolynomial σ (A ⧸ I ^ n)) : Prop :=
  ∀ ⦃m n : ℕ⦄ (hmn : m ≤ n),
    MvPolynomial.map (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn)) (family n) = family m

/-- The inverse-limit topology on the adic completion of the polynomial ring. -/
@[implicit_reducible]
def limitTopology : TopologicalSpace (IAdicRestrictedPowerSeries σ I) :=
  (AdicCompletion.limitUniformSpace (I.map (algebraMap A (MvPolynomial σ A)))).toTopologicalSpace

end IAdicRestrictedPowerSeries
