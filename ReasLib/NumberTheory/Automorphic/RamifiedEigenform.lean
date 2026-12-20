/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import ReasLib.NumberTheory.Automorphic.RamifiedHecke
public import ReasLib.NumberTheory.Automorphic.GaloisRepresentation

/-!
# Satake eigenvalues and ramified Frobenius attachment
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Matrix
open Finset TopologicalSpace
open scoped RestrictedProduct

universe u v

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable (X : SchemeOverField k)
variable [Curve X] [Smooth X.hom]  [GeometricallyIrreducible X.hom]

/-- The Satake/Hecke eigenvalue package of a `GL (Fin n)` eigenform on the open
`U`, recording the eigenvalues of `T_{v,i}` for `i = 1, …, n`. -/
structure EigenformGL (n : ℕ) (U : X.left.Opens) (Λ : Type v) [CommRing Λ] where
  /-- The Hecke eigenvalues of the operators `T_{v,i}` for
  `i = 1, …, n`. -/
  eigenvalue : closedPoints (restrictOpen X U).left → Fin n → Λ

namespace EigenformGL

variable {X}
variable {n : ℕ} {U : X.left.Opens} {Λ : Type v} [CommRing Λ]

/-- The eigenvalue system with the given eigenvalue family. -/
def of (eigenvalue : closedPoints (restrictOpen X U).left → Fin n → Λ) :
    EigenformGL X n U Λ where
  eigenvalue := eigenvalue

/-- The extended Satake eigenvalues, with `lambda v 0 = 1`. -/
def lambda (f : EigenformGL X n U Λ)
    (v : closedPoints (restrictOpen X U).left) : Fin (n + 1) → Λ :=
  Fin.cases 1 fun j ↦ f.eigenvalue v j

end EigenformGL

/-- The Satake polynomial
`∑ i, (-1)^i q^{Nat.choose i 2} * lam i * X^{n-i}` attached to a family of Hecke
eigenvalues. -/
def satakeCharpoly (n : ℕ) {Λ : Type v} [CommRing Λ]
    (q : ℕ) (lam : Fin (n + 1) → Λ) : Polynomial Λ :=
  ∑ i : Fin (n + 1),
    Polynomial.C ((-1 : Λ) ^ (i : ℕ) * (q : Λ) ^ Nat.choose (i : ℕ) 2 * lam i) *
      Polynomial.X ^ (n - (i : ℕ))

namespace EigenformGL

variable {X}
variable {n : ℕ} {U : X.left.Opens} {Λ : Type v} [CommRing Λ]

/-- The last Satake eigenvalue `lambda v (Fin.last n)` is a unit of the valuation
ring of `PadicAlgCl ℓ`, equivalently
`(PadicAlgCl.valued ℓ).v (lambda v (Fin.last n)) = 1`. -/
def lambda_last_is_integral_unit {ℓ : ℕ} [Fact ℓ.Prime]
    (f : EigenformGL X n U (PadicAlgCl ℓ)) : Prop :=
  ∀ v, (PadicAlgCl.valued ℓ).v (lambda f v (Fin.last n)) = 1

end EigenformGL

end AlgebraicGeometry.SchemeOverField
