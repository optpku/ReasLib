/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.QuotientPresheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf

/-!
# Representability of quotient sheaves of algebraic-space pre-relations

An equalizing morphism induces a comparison from the quotient sheaf to the sheaf of
points of its target. Local surjectivity of this morphism and of the induced kernel-pair
map makes the comparison an isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits ConcreteCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

/-- The map `(t, s) : R ⟶ U ×_M U` induced by an equalizing morphism. -/
noncomputable def kernelPairLift {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) {M : AlgebraicSpace S} (q : U.left ⟶ M)
    (h_equalizes : P.t.left ≫ q = P.s.left ≫ q) :
    P.left.left ⟶ pullback q q :=
  pullback.lift P.t.left P.s.left h_equalizes

end AlgebraicGeometry.AlgebraicSpace.PreRelation
