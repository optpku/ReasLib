/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.Connection

/-!
# Scalar multiplication on de Rham terms

`Connection.deRhamScalarComponent` gives the additive endomorphism induced by a
scalar in each degree. In degree zero it multiplies the coefficient module by
the scalar. In positive degrees it tensors this multiplication with the identity
on exterior forms.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u v

namespace Connection

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] [Algebra A B]
variable {Ω : Type v} [AddCommGroup Ω] [Module B Ω] [Module A Ω] [IsScalarTower A B Ω]
variable {M : Type v} [AddCommGroup M] [Module B M]
variable {d : Derivation A B Ω} {δ : DifferentialOperator.DeRham.Family A B Ω}

/-- Multiplication by a scalar on each term of the de Rham complex of a connection. -/
def deRhamScalarComponent (conn : Connection d M) (a : B) :
    ∀ n, deRhamTerm conn n ⟶ deRhamTerm conn n
  | 0 => AddCommGrpCat.ofHom (LinearMap.lsmul B M a).toAddMonoidHom
  | degree + 1 =>
      AddCommGrpCat.ofHom
        (TensorProduct.map (LinearMap.lsmul B M a)
          (LinearMap.id : exteriorPower.form B Ω (degree + 1) →ₗ[B]
            exteriorPower.form B Ω (degree + 1))).toAddMonoidHom

end Connection
