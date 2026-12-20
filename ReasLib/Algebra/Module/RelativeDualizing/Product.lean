/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Finiteness.Prod
public import ReasLib.Algebra.Category.ModuleCat.Product
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.OpenImmersion.BasicOpen
public import ReasLib.LinearAlgebra.TensorProduct.RightModule
public import ReasLib.RingTheory.QuasiFinite.FiniteType

import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Products of algebras in relative duality

The `Algebra.Product` scope gives a product of two algebra extensions its
coordinatewise algebra structure and the corresponding scalar tower over a
common base. On spectra this product map is an open immersion when the two
component maps are open immersions.

The product of two finite-type quasi-finite algebras over the same base is
again finite-type quasi-finite. The proof identifies each fiber of the product
with the product of the two fibers.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct TensorProduct.Right

universe u

namespace Algebra.Product

/-- The componentwise algebra structure on a product of two algebra extensions. -/
@[reducible]
def map
    (B' B C' C : Type u) [CommRing B'] [CommRing B] [CommRing C'] [CommRing C]
    [Algebra B' B] [Algebra C' C] :
    Algebra (B' × C') (B × C) :=
  (RingHom.prodMap (algebraMap B' B) (algebraMap C' C)).toAlgebra

scoped[Algebra.Product] attribute [instance] map

/-- The componentwise product algebra map acts coordinatewise. -/
theorem map_apply
    (B' B C' C : Type u) [CommRing B'] [CommRing B] [CommRing C'] [CommRing C]
    [Algebra B' B] [Algebra C' C] (x : B' × C') :
    algebraMap (B' × C') (B × C) x =
      (algebraMap B' B x.1, algebraMap C' C x.2) := by
  rfl

/-- Componentwise product algebra maps form a scalar tower over a common base. -/
scoped instance mapIsScalarTower
    (A B' B C' C : Type u)
    [CommRing A] [CommRing B'] [CommRing B] [CommRing C'] [CommRing C]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Algebra A C'] [Algebra C' C] [Algebra A C] [IsScalarTower A C' C] :
    IsScalarTower A (B' × C') (B × C) := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  apply Prod.ext
  · exact congrArg (fun f : A →+* B ↦ f a) (IsScalarTower.algebraMap_eq A B' B)
  · exact congrArg (fun f : A →+* C ↦ f a) (IsScalarTower.algebraMap_eq A C' C)

/-- The spectrum map of a componentwise product algebra is an open immersion when
the two component spectrum maps are open immersions. -/
scoped instance instIsOpenImmersionSpecMap
    (B' B C' C : Type u) [CommRing B'] [CommRing B] [CommRing C'] [CommRing C]
    [Algebra B' B] [Algebra C' C]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B)))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap C' C)))] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (B' × C') (B × C)))) := by
  have h : coprodSpec B C ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (B' × C') (B × C))) =
      coprod.map (Spec.map (CommRingCat.ofHom (algebraMap B' B)))
        (Spec.map (CommRingCat.ofHom (algebraMap C' C))) ≫ coprodSpec B' C' := by
    apply coprod.hom_ext
    · simp only [coprodSpec_inl_assoc, coprod.inl_map_assoc,
        coprodSpec_inl, ← Spec.map_comp]
      congr 1
    · simp only [coprodSpec_inr_assoc, coprod.inr_map_assoc,
        coprodSpec_inr, ← Spec.map_comp]
      congr 1
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsOpenImmersion (coprodSpec B C), h]
  infer_instance

end Algebra.Product

open scoped Algebra.Product

namespace Algebra.FiniteType.QuasiFinite

/-- The product of two finite-type quasi-finite algebras over a common base is
finite-type quasi-finite. -/
theorem prod
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C]
    (hB : Algebra.FiniteType.QuasiFinite A B)
    (hC : Algebra.FiniteType.QuasiFinite A C) :
    Algebra.FiniteType.QuasiFinite A (B × C) := by
  letI : Algebra.FiniteType A B := hB.1
  letI : Algebra.FiniteType A C := hC.1
  letI : Algebra.QuasiFinite A B := hB.2
  letI : Algebra.QuasiFinite A C := hC.2
  refine ⟨inferInstance, ⟨fun P hP ↦ ?_⟩⟩
  exact Module.Finite.equiv
    (_root_.TensorProduct.prodRight A P.ResidueField P.ResidueField B C).symm

end Algebra.FiniteType.QuasiFinite

namespace Algebra.RelativeDualizingModule

private theorem prod_smul
    (B' B C' C : Type u) [CommRing B'] [CommRing B] [CommRing C'] [CommRing C]
    [Algebra B' B] [Algebra C' C] (r : B' × C') (bc : B × C) :
    r • bc = (r.1 • bc.1, r.2 • bc.2) := by
  simp only [Algebra.smul_def, Algebra.Product.map_apply]
  rfl

end Algebra.RelativeDualizingModule
