/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Norm.Projective
public import ReasLib.RingTheory.Flatness.LocallyFree.Finite
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Polynomial power extensions

The quotient by the relation `Y^n - X` identifies explicitly with a polynomial ring,
with base generator mapping to the nth power of the polynomial variable.
-/

@[expose] public section

noncomputable section

universe u

open Polynomial

/-- The relation `Y^n - X` in the iterated polynomial ring `R[X][Y]`. -/
def PolynomialPower.powerRel (R : Type u) [CommRing R] (n : ℕ) :
    Polynomial (Polynomial R) :=
  X ^ n - C (X : Polynomial R)

/-- The quotient presentation of the polynomial power extension with relation `Y^n = X`. -/
abbrev PolynomialPower (R : Type u) [CommRing R] (n : ℕ) : Type u :=
  AdjoinRoot (PolynomialPower.powerRel R n)

namespace PolynomialPower

/-- The defining relation of the polynomial power extension is `Y^n - X`. -/
theorem powerRel_def (R : Type u) [CommRing R] (n : ℕ) :
    powerRel R n = X ^ n - C (X : Polynomial R) := rfl

/-- Evaluation at the adjoined root as a homomorphism of algebras over the coefficient ring. -/
def ofPolynomial {R : Type u} [CommRing R] (n : ℕ) :
    Polynomial R →ₐ[R] PolynomialPower R n :=
  aeval (AdjoinRoot.root (powerRel R n))

/-- Evaluation into the power extension is polynomial evaluation at its adjoined root. -/
theorem ofPolynomial_apply {R : Type u} [CommRing R] (n : ℕ) (p : Polynomial R) :
    ofPolynomial n p = aeval (AdjoinRoot.root (powerRel R n)) p := rfl

/-- Evaluation from the power extension to a polynomial ring sends the root to `X`
and the base generator to `X^n`. -/
def toPolynomial {R : Type u} [CommRing R] (n : ℕ) :
    PolynomialPower R n →ₐ[R] Polynomial R :=
  AdjoinRoot.liftAlgHom (powerRel R n) (aeval (X ^ n : Polynomial R)) X
    (by simp [powerRel])

/-- Evaluation from the power extension sends its adjoined root to the polynomial variable. -/
theorem toPolynomial_root {R : Type u} [CommRing R] (n : ℕ) :
    toPolynomial n (AdjoinRoot.root (powerRel R n)) = (X : Polynomial R) := by
  simp [toPolynomial]

/-- Evaluation from the power extension restricts on the base ring to evaluation at `X^n`. -/
theorem toPolynomial_algebraMap {R : Type u} [CommRing R] (n : ℕ) (p : Polynomial R) :
    toPolynomial n (algebraMap (Polynomial R) (PolynomialPower R n) p) =
      aeval (X ^ n : Polynomial R) p := by
  change toPolynomial n (AdjoinRoot.of (powerRel R n) p) = _
  simp [toPolynomial]

/-- The powers of the adjoined root form a basis of the nonzero polynomial power extension. -/
def powerBasis {R : Type u} [CommRing R] (n : ℕ) [NeZero n] :
    PowerBasis (Polynomial R) (PolynomialPower R n) :=
  AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_sub_C (X : Polynomial R) (NeZero.ne n))

/-- The nonzero polynomial power extension is finite over its polynomial base ring. -/
instance (priority := 1100) instFinite {R : Type u} [CommRing R] (n : ℕ) [NeZero n] :
    Module.Finite (Polynomial R) (PolynomialPower R n) :=
  Module.Finite.of_basis (powerBasis n).basis

/-- The nonzero polynomial power extension is projective over its polynomial base ring. -/
instance (priority := 1100) instProjective {R : Type u} [CommRing R] (n : ℕ) [NeZero n] :
    Module.Projective (Polynomial R) (PolynomialPower R n) :=
  Module.Projective.of_basis (powerBasis n).basis

end PolynomialPower
