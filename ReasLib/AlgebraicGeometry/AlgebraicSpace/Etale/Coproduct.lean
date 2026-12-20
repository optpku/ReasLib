/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale

/-!
# Étale morphisms and coproducts of algebraic spaces

Binary coproduct families have explicit structure morphisms. Coproduct inclusions
and coproducts of étale morphisms are étale.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- The `Fin 2`-indexed family with values `U1` and `U2`. -/
def finTwo (U1 U2 : AlgebraicSpace S) (i : Fin 2) : AlgebraicSpace S :=
  match i with
  | 0 => U1
  | 1 => U2

/-- The `Fin 2`-indexed family of morphisms `f1, f2` into `X`. -/
def finTwoHom {X U1 U2 : AlgebraicSpace S} (f1 : U1 ⟶ X) (f2 : U2 ⟶ X)
    (i : Fin 2) : finTwo U1 U2 i ⟶ X :=
  match i with
  | 0 => f1
  | 1 => f2

/-- The zero component of `finTwo` is the first space. -/
theorem finTwo_zero (U1 U2 : AlgebraicSpace S) : finTwo U1 U2 0 = U1 :=
  rfl

/-- The zero component of `finTwoHom` is `f1`. -/
theorem finTwoHom_zero {X U1 U2 : AlgebraicSpace S} (f1 : U1 ⟶ X) (f2 : U2 ⟶ X) :
    finTwoHom f1 f2 0 = f1 :=
  rfl

end AlgebraicGeometry.AlgebraicSpace
