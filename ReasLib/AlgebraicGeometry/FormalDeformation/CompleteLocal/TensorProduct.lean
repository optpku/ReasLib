/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.RingTheory.AdicCompletion.Noetherian
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.ResidueMap

/-!
# Completed tensor product in `CompleteLocalAlgCat`

The coproduct of `R` and `S` in `Ĉ_Λ` is the adic completion of `R.carrier ⊗[Λ] S.carrier`
at the kernel of the canonical map to `k` induced by the two residue identifications.
-/

@[expose] public section

open CategoryTheory IsLocalRing Algebra.TensorProduct
open CategoryTheory.Limits (BinaryCofan HasColimit HasBinaryCoproducts pair ColimitCocone IsColimit)
open scoped TensorProduct

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

noncomputable section

/-- The distinguished maximal ideal `m` of `R.carrier ⊗[Λ] S.carrier` is the kernel of the
canonical map to `k`. -/
def tensorAdicIdeal (R S : CompleteLocalAlgCat Λ k) :
    Ideal (R.carrier ⊗[Λ] S.carrier) :=
  RingHom.ker (productMap (residueFieldHom R) (residueFieldHom S)).toRingHom

/-- A right inverse obtained by lifting the given residue class in `R` and including it
in the tensor. `Quotient.out` selects a representative of this existing quotient class. -/
theorem residueFieldHom_productMap_rightInverse (R S : CompleteLocalAlgCat Λ k) :
    Function.RightInverse
      (fun x : k ↦ (Quotient.out (R.residueFieldIso.symm x)) ⊗ₜ[Λ] (1 : S.carrier))
      (productMap (residueFieldHom R) (residueFieldHom S)) := by
  intro x
  change residueFieldHom R (Quotient.out (R.residueFieldIso.symm x)) *
    residueFieldHom S 1 = x
  change R.residueFieldIso
      (Ideal.Quotient.mk R.maximalIdeal (Quotient.out (R.residueFieldIso.symm x))) *
    residueFieldHom S 1 = x
  simp only [map_one, mul_one]
  calc
    _ = R.residueFieldIso (R.residueFieldIso.symm x) :=
      congrArg (fun y => R.residueFieldIso y)
        (Ideal.Quotient.mk_out (I := R.maximalIdeal) (R.residueFieldIso.symm x))
    _ = x := R.residueFieldIso.apply_symm_apply x

/-- The canonical map `R.carrier ⊗[Λ] S.carrier →ₐ[Λ] k` is surjective. -/
theorem residueFieldHom_productMap_surjective (R S : CompleteLocalAlgCat Λ k) :
    Function.Surjective (productMap (residueFieldHom R) (residueFieldHom S)) :=
  (residueFieldHom_productMap_rightInverse R S).surjective

/-- The uncompleted coproduct map `R.carrier ⊗[Λ] S.carrier →ₐ[Λ] T.carrier`. -/
def tensorLift {R S T : CompleteLocalAlgCat Λ k} (f : Hom R T) (g : Hom S T) :
    R.carrier ⊗[Λ] S.carrier →ₐ[Λ] T.carrier :=
  productMap f.hom g.hom

end

end CompleteLocalAlgCat
