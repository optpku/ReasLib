/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Trace
public import ReasLib.AlgebraicGeometry.GroupScheme.AbelianVariety
public import ReasLib.AlgebraicGeometry.GroupScheme.RationalPoints

/-!
# Endomorphisms and rational torsion of abelian varieties

An endomorphism of an abelian variety over a field induces an endomorphism of its
group of rational points by postcomposition. For a nonzero natural number `ℓ`,
the subgroup of rational points killed by `ℓ` carries a `ZMod ℓ`-module structure.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped AlgebraicGeometry CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.AbelianVariety

variable {k : Type u} [Field k]
variable {A : SchemeOverField k} [GrpObj A] [AbelianVariety A]

/-- Postcomposition with a group-scheme endomorphism of an abelian variety. -/
def homCompRight (f : A ⟶ A) [IsMonHom f] :
    (𝟙_ (SchemeOverField k) ⟶ A) →* (𝟙_ (SchemeOverField k) ⟶ A) where
  toFun p := p ≫ f
  map_one' := MonObj.one_comp f
  map_mul' p q := MonObj.mul_comp p q f

/-- The additive endomorphism induced on the group of rational points. -/
def rationalPointsMap (f : A ⟶ A) [IsMonHom f] :
    SchemeOverField.rationalPoints A →+ SchemeOverField.rationalPoints A :=
  (homCompRight f).toAdditive

/-- Rational `ℓ`-torsion of an abelian variety is a `ZMod ℓ`-module. -/
instance instModule_rationalTorsion (ℓ : ℕ) [NeZero ℓ] :
    Module (ZMod ℓ)
      (AddSubgroup.torsionBy (SchemeOverField.rationalPoints A) (ℓ : ℤ)) :=
  AddSubgroup.torsionBy.zmodModule

end AlgebraicGeometry.AbelianVariety
