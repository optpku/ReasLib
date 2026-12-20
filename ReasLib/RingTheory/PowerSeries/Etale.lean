/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.RingHom.Etale

/-!
# Laurent Kummer factors over complex power series

For an exponent `n`, the Laurent Kummer factor is the quotient of the Laurent
polynomial ring over `PowerSeries ℂ` by the relation `T ^ n = X`, where `X`
is the power series variable and `T` is the invertible Laurent variable.

The module defines the canonical map to each factor and the map to a product
whose components are identity maps on `PowerSeries ℂ` or Kummer maps with
independently chosen exponents.
-/

@[expose] public section

universe u

noncomputable section

namespace PowerSeries

/-- The ideal imposing the relation `T ^ n = X` in the Laurent polynomial ring over
`PowerSeries ℂ`. -/
def kummerIdeal (n : ℕ) :
    Ideal (LaurentPolynomial (PowerSeries ℂ)) :=
  Ideal.span {LaurentPolynomial.T (1 : ℤ) ^ n -
    LaurentPolynomial.C (PowerSeries.X : PowerSeries ℂ)}

/-- The Laurent Kummer factor obtained by imposing `T ^ n = X`. -/
abbrev kummerFactor (n : ℕ) : Type :=
  LaurentPolynomial (PowerSeries ℂ) ⧸ kummerIdeal n

/-- The canonical map from `PowerSeries ℂ` to its `n`th Laurent Kummer factor. -/
def kummerMap (n : ℕ) :
    PowerSeries ℂ →+* kummerFactor n :=
  (Ideal.Quotient.mk (kummerIdeal n)).comp
    (LaurentPolynomial.C : PowerSeries ℂ →+* LaurentPolynomial (PowerSeries ℂ))

/-- The base map into a finite product of trivial and Laurent Kummer factors. -/
def productMap {I₀ I₁ : Type u} (n : I₁ → ℕ) :
    PowerSeries ℂ →+*
      ((I₀ → PowerSeries ℂ) × (∀ i, kummerFactor (n i))) :=
  (RingHom.pi (fun _ : I₀ ↦ RingHom.id (PowerSeries ℂ))).prod
    (RingHom.pi (fun i ↦ kummerMap (n i)))

end PowerSeries
