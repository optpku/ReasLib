/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.QuotientSheaf.Representability
public import stacks_project.Chap78.Definition_78_19_1_QuotientSheaf

/-!
# Representability of quotient sheaves of algebraic-space pre-relations

This compatibility module checks the shared comparison `(t, s) : R ⟶ U ×_M U` and
descent `U/R ⟶ uliftSheaf M` induced by an equalizing morphism `q : U ⟶ M`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits ConcreteCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

#check (AlgebraicGeometry.AlgebraicSpace.PreRelation.kernelPairLift :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) {M : AlgebraicSpace S} (q : U.left ⟶ M)
    (h_equalizes : P.t.left ≫ q = P.s.left ≫ q),
    P.left.left ⟶ pullback q q)

end AlgebraicGeometry.AlgebraicSpace.PreRelation
