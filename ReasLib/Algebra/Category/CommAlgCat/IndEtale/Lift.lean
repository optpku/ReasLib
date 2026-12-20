/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import ReasLib.Algebra.Category.CommAlgCat.IndEtale.BaseChange

/-!
# Lifting ind-étale algebras along a quotient

The right adjoint `v` of reduction modulo `I` is the colimit of the small
category of relative-dimension-zero standard-étale factorizations
`A → B → Ĉ`, representing étale factorizations up to isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TensorProduct

noncomputable section

universe u

namespace CommAlgCat.IndEtale

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- Restriction of scalars from an ind-étale `A ⧸ I`-algebra to `A`. -/
instance instAlgebra (Cbar : IndEtale.{u} (A ⧸ I)) : Algebra A Cbar :=
  RingHom.toAlgebra ((algebraMap (A ⧸ I) Cbar).comp (algebraMap A (A ⧸ I)))

/-- The scalar tower `A → A ⧸ I → Ĉ` for an ind-étale algebra over the quotient. -/
instance instIsScalarTower (Cbar : IndEtale.{u} (A ⧸ I)) : IsScalarTower A (A ⧸ I) Cbar :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The colimit of the factorization diagram in `CommAlgCat A`. -/
abbrev liftColimit (Cbar : IndEtale.{u} (A ⧸ I)) : CommAlgCat.{u} A :=
  colimit (diagram A Cbar)

/-- Unfolding lemma for the lift colimit. -/
theorem liftColimit_eq (Cbar : IndEtale.{u} (A ⧸ I)) :
    liftColimit I Cbar = colimit (diagram A Cbar) := rfl

/-- The underlying ring diagram of the given factorization diagram. -/
def liftRingDiagram (Cbar : IndEtale.{u} (A ⧸ I)) :
    FactorizationIndex A Cbar ⥤ CommRingCat.{u} :=
  diagram A Cbar ⋙ forget₂ (CommAlgCat A) CommRingCat

/-- Lift the finitely many coefficients of a polynomial along the quotient map.
The only choice is from the native surjectivity of the quotient map. -/
def liftPolynomial {n : ℕ} (p : MvPolynomial (Fin n) (A ⧸ I)) :
    MvPolynomial (Fin n) A :=
  p.support.sum fun d ↦
    MvPolynomial.monomial d (Ideal.Quotient.mk_surjective (p.coeff d)).choose

/-- The determinant of the lifted square Jacobian before localization. -/
def liftedJacobian {n : ℕ} (relations : Fin n → MvPolynomial (Fin n) (A ⧸ I)) :
    MvPolynomial (Fin n) A :=
  Matrix.det (jacobiMatrix n (fun i ↦ liftPolynomial I (relations i)))

/-- Lift the relations and add a variable making the lifted Jacobian invertible. -/
def liftedRelations {n : ℕ} (relations : Fin n → MvPolynomial (Fin n) (A ⧸ I)) :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) A :=
  Fin.cases
    (MvPolynomial.X 0 * MvPolynomial.rename Fin.succ (liftedJacobian I relations) - 1)
    (fun i ↦ MvPolynomial.rename Fin.succ (liftPolynomial I (relations i)))

end CommAlgCat.IndEtale
