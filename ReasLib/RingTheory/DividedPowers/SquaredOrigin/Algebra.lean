/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.NumberTheory.Padics.Localization
public import Mathlib.RingTheory.DividedPowers.Padic
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.DividedPowers.Extension
public import ReasLib.RingTheory.DividedPowers.Prime.Basic
public import ReasLib.RingTheory.DividedPowers.Thickening

/-!
# Coordinate and witness rings for the squared origin

The coordinate ring `𝔽_p[x, y] / (x², xy, y²)` is presented by reducing
`ℤ_[p][x, y]` modulo `(p, x², xy, y²)`. The witness ring adds variables `u` and
`v` with square zero that are annihilated by `x` and `y`. Its relations also kill
the cubic monomials in `x` and `y`.

The formula for the prime divided power on polynomial representatives uses the
coefficients of `x²` and `y²` and, at `p = 2`, includes a term in `uv`.
The module also defines the endomorphism of the presenting polynomial ring
that raises the variables to their `p`th powers and fixes the coefficients.
-/

@[expose] public section

noncomputable section

open DividedPowers Function

namespace Crystalline.SquaredOrigin

/-- Coordinates on `𝔽_p[x, y] / (x², xy, y²)`. -/
inductive Coord where
  | x
  | y
  deriving DecidableEq

/-- Coordinates on the witness algebra `B`, including the kernel generators `u` and `v`. -/
inductive WitnessVar where
  | x
  | y
  | u
  | v
  deriving DecidableEq

/-- The ideal `(x², xy, y²)` in `𝔽_p[x, y]`. -/
def coordinateIdeal (p : ℕ) [Fact p.Prime] : Ideal (MvPolynomial Coord (ZMod p)) :=
  Ideal.span
    ({MvPolynomial.X Coord.x ^ 2,
      MvPolynomial.X Coord.x * MvPolynomial.X Coord.y,
      MvPolynomial.X Coord.y ^ 2} : Set (MvPolynomial Coord (ZMod p)))

/-- The coordinate ring `C = 𝔽_p[x, y] / (x², xy, y²)`. -/
abbrev coordinateRing (p : ℕ) [Fact p.Prime] : Type :=
  MvPolynomial Coord (ZMod p) ⧸ coordinateIdeal p

/-- The polynomial ring `P = ℤ_[p][x, y]`. -/
abbrev polynomialRing (p : ℕ) [Fact p.Prime] : Type :=
  MvPolynomial Coord ℤ_[p]

/-- The divided-power ideal `(p) ⊂ ℤ_[p]`. -/
abbrev padicIdeal (p : ℕ) [Fact p.Prime] : Ideal ℤ_[p] :=
  Ideal.span {(p : ℤ_[p])}

/-- The presentation ideal `J = (x², xy, y², p) ⊂ P`. -/
def presentationIdeal (p : ℕ) [Fact p.Prime] : Ideal (polynomialRing p) :=
  Ideal.span
    ({MvPolynomial.X Coord.x ^ 2,
      MvPolynomial.X Coord.x * MvPolynomial.X Coord.y,
      MvPolynomial.X Coord.y ^ 2,
      (p : polynomialRing p)} : Set (polynomialRing p))

/-- The presentation `P → C`, reducing coefficients modulo `p` and quotienting by `(x², xy, y²)`. -/
def presentation (p : ℕ) [Fact p.Prime] : polynomialRing p →ₐ[ℤ_[p]] coordinateRing p :=
  (Ideal.Quotient.mkₐ ℤ_[p] (coordinateIdeal p)).comp
    (MvPolynomial.mapAlgHom (Algebra.ofId ℤ_[p] (ZMod p)))

/-- The ideal of relations defining the witness ring `B`. `uv` is not a relation. -/
def witnessIdeal (p : ℕ) [Fact p.Prime] : Ideal (MvPolynomial WitnessVar (ZMod p)) :=
  Ideal.span
    ({MvPolynomial.X WitnessVar.x ^ 3,
      MvPolynomial.X WitnessVar.x ^ 2 * MvPolynomial.X WitnessVar.y,
      MvPolynomial.X WitnessVar.x * MvPolynomial.X WitnessVar.y ^ 2,
      MvPolynomial.X WitnessVar.y ^ 3,
      MvPolynomial.X WitnessVar.x * MvPolynomial.X WitnessVar.u,
      MvPolynomial.X WitnessVar.y * MvPolynomial.X WitnessVar.u,
      MvPolynomial.X WitnessVar.x * MvPolynomial.X WitnessVar.v,
      MvPolynomial.X WitnessVar.y * MvPolynomial.X WitnessVar.v,
      MvPolynomial.X WitnessVar.u ^ 2,
      MvPolynomial.X WitnessVar.v ^ 2} : Set (MvPolynomial WitnessVar (ZMod p)))

/-- The witness ring `B = 𝔽_p[x, y, u, v] / (x³, x²y, xy², y³, xu, yu, xv, yv, u², v²)`. -/
abbrev witnessRing (p : ℕ) [Fact p.Prime] : Type :=
  MvPolynomial WitnessVar (ZMod p) ⧸ witnessIdeal p

/-- The image of a witness coordinate in `B`. -/
def witnessGen (p : ℕ) [Fact p.Prime] (i : WitnessVar) : witnessRing p :=
  Ideal.Quotient.mk (witnessIdeal p) (MvPolynomial.X i)

/-- The product `uv` in `B`. -/
def witnessUv (p : ℕ) [Fact p.Prime] : witnessRing p :=
  witnessGen p WitnessVar.u * witnessGen p WitnessVar.v

/-- Images of the witness variables in `C`: `x` and `y` are preserved and `u`, `v` go to zero. -/
def witnessVarImage (p : ℕ) [Fact p.Prime] : WitnessVar → coordinateRing p
  | WitnessVar.x => Ideal.Quotient.mk (coordinateIdeal p) (MvPolynomial.X Coord.x)
  | WitnessVar.y => Ideal.Quotient.mk (coordinateIdeal p) (MvPolynomial.X Coord.y)
  | WitnessVar.u => 0
  | WitnessVar.v => 0

/-- The polynomial-level map `𝔽_p[x, y, u, v] → C` before quotienting by the relations of `B`. -/
def witnessPolynomialToCoordinate (p : ℕ) [Fact p.Prime] :
    MvPolynomial WitnessVar (ZMod p) →ₐ[ZMod p] coordinateRing p :=
  MvPolynomial.aeval (witnessVarImage p)

/-- Inclusion of the two polynomial coordinates into the four witness variables. -/
def coordToWitness : Coord → WitnessVar
  | Coord.x => WitnessVar.x
  | Coord.y => WitnessVar.y

/-- The obvious map `P → B`, reducing coefficients modulo `p` and sending `x, y` to themselves. -/
def polynomialToWitness (p : ℕ) [Fact p.Prime] : polynomialRing p →+* witnessRing p :=
  (Ideal.Quotient.mk (witnessIdeal p)).comp
    ((MvPolynomial.rename coordToWitness).toRingHom.comp
      (MvPolynomial.map PadicInt.toZMod))

/-- The prime operation on representatives reads the quadratic coefficients and, at `p = 2`,
adds the product of the linear `u` and `v` coefficients times `uv`. -/
def preDpow (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial WitnessVar (ZMod p)) : MvPolynomial WitnessVar (ZMod p) :=
  MvPolynomial.C ((f.coeff (Finsupp.single WitnessVar.x 2)) ^ p) * MvPolynomial.X WitnessVar.u +
    MvPolynomial.C ((f.coeff (Finsupp.single WitnessVar.y 2)) ^ p) * MvPolynomial.X WitnessVar.v +
    if p = 2 then
      MvPolynomial.C (f.coeff (Finsupp.single WitnessVar.u 1) *
        f.coeff (Finsupp.single WitnessVar.v 1)) *
          MvPolynomial.X WitnessVar.u * MvPolynomial.X WitnessVar.v
    else 0

/-- The endomorphism of `P` induced by `x ↦ x^p` and `y ↦ y^p`, fixing `ℤ_[p]`. -/
def polynomialFrobenius (p : ℕ) [Fact p.Prime] :
    polynomialRing p →ₐ[ℤ_[p]] polynomialRing p :=
  MvPolynomial.aeval fun i : Coord ↦ MvPolynomial.X i ^ p

end Crystalline.SquaredOrigin
