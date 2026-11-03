/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.PolynomialTower.Differentials
public import stacks_project.Chap92.Lemma_92_7_1_Omega
public import stacks_project.Chap92.«92_7_0_2_Triple»

/-!
# Compatibility with polynomial triples

The differential sequence on legacy polynomial triples is obtained by precomposing
with the functor to commutative polynomial squares.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false

namespace RingedSite.Cotangent.PolynomialTriple

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

variable {A B C}

private abbrev qAsA (X : PolynomialTriple A B C) : CommAlgCat A :=
  @CommAlgCat.of A _ X.Q _ (algebraAQ X)

private def pqMap (X : PolynomialTriple A B C) : CommAlgCat.of A X.P ⟶ qAsA X :=
  @CommAlgCat.ofHom A _ X.P X.Q _ _ _ (algebraAQ X)
    (@AlgHom.mk A X.P X.Q _ _ _ _ (algebraAQ X) (algebraMap X.P X.Q) (fun _ ↦ rfl))

private def qcMap (X : PolynomialTriple A B C) : qAsA X ⟶ CommAlgCat.of A C :=
  @CommAlgCat.ofHom A _ X.Q C _ (algebraAQ X) _ _
    (@AlgHom.mk A X.Q C _ _ _ (algebraAQ X) _ (toCRingHom X) (fun a ↦ by
        change X.toC (algebraMap X.P X.Q (algebraMap A X.P a)) = algebraMap A C a
        rw [@AlgHom.commutes X.P X.Q C _ _ _ X.algebraPQ (algebraPCOf X.toB) X.toC]
        change algebraMap B C (X.toB (algebraMap A X.P a)) = algebraMap A C a
        rw [X.toB.commutes, ← IsScalarTower.algebraMap_apply]))

private def towerObj (X : PolynomialTriple A B C) : Algebra.PolynomialTower A B C :=
  Algebra.PolynomialTower.ofSquare (pqMap X) (CommAlgCat.ofHom X.toB) (qcMap X)
    (by
      ext p
      exact (@AlgHom.commutes X.P X.Q C _ _ _ X.algebraPQ (algebraPCOf X.toB)
        X.toC p).symm)
    X.isPolynomialP
    (by
      change @Algebra.IsPolynomial X.P X.Q _ _ (algebraMap X.P X.Q).toAlgebra
      rw [toAlgebra_algebraMap]
      exact X.isPolynomialQ)

variable (A B C)

end RingedSite.Cotangent.PolynomialTriple
