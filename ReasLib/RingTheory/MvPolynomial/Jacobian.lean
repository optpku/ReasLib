/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Jacobian matrices of multivariable polynomials

This file defines Jacobian matrices evaluated in residue fields and at the origin,
and states regularity and dimension criteria for polynomial quotients at the origin.
-/

@[expose] public section

noncomputable section

universe u v w

namespace MvPolynomial

variable {R : Type u} [CommRing R] {σ : Type v} {ι : Type w}

/-- The Jacobian matrix of a family of multivariable polynomials, evaluated in the
residue field at a prime ideal. -/
noncomputable def jacobiMatrixAt (g : ι → MvPolynomial σ R)
    (q : Ideal (MvPolynomial σ R)) [q.IsPrime] : Matrix σ ι q.ResidueField :=
  fun j i ↦ algebraMap (MvPolynomial σ R) q.ResidueField (pderiv j (g i))

/-- The Jacobian matrix of a finite polynomial family, with relation rows and variable
columns, evaluated at the origin. -/
def jacobianAtOrigin {k : Type u} [Field k] {n c : ℕ}
    (f : Fin c → MvPolynomial (Fin n) k) : Matrix (Fin c) (Fin n) k :=
  fun j i ↦ eval (0 : Fin n → k) (pderiv i (f j))

/-- The coordinate ring of a finite polynomial presentation is the quotient by its relations. -/
abbrev coordRing (k : Type u) [Field k] (n : ℕ) {c : ℕ}
    (f : Fin c → MvPolynomial (Fin n) k) : Type u :=
  MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)

/-- The origin ideal in a polynomial quotient is the image of the ideal of variables. -/
def originIdeal (k : Type u) [Field k] (n : ℕ) {c : ℕ}
    (f : Fin c → MvPolynomial (Fin n) k) : Ideal (coordRing k n f) :=
  Ideal.map (Ideal.Quotient.mk (Ideal.span (Set.range f))) (idealOfVars (Fin n) k)

/-- The repeated coordinate relation `X 0, X 0` in two variables. -/
def redundantRelations (k : Type u) [Field k] : Fin 2 → MvPolynomial (Fin 2) k :=
  fun _ ↦ X (0 : Fin 2)

end MvPolynomial
