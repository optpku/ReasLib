/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.Product

@[expose] public section

open AlgebraicGeometry
open scoped Algebra.DualModule Algebra.Product TensorProduct TensorProduct.Right

universe u

#check (Algebra.Product.map :
  ∀ (B' B C' C : Type u) [CommRing B'] [CommRing B] [CommRing C'] [CommRing C]
    [Algebra B' B] [Algebra C' C], Algebra (B' × C') (B × C))

#check (Algebra.Product.map_apply :
  ∀ (B' B C' C : Type u) [CommRing B'] [CommRing B] [CommRing C'] [CommRing C]
    [Algebra B' B] [Algebra C' C] (x : B' × C'),
    algebraMap (B' × C') (B × C) x =
      (algebraMap B' B x.1, algebraMap C' C x.2))

#check (Algebra.Product.mapIsScalarTower :
  ∀ (A B' B C' C : Type u)
    [CommRing A] [CommRing B'] [CommRing B] [CommRing C'] [CommRing C]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Algebra A C'] [Algebra C' C] [Algebra A C] [IsScalarTower A C' C],
    IsScalarTower A (B' × C') (B × C))

#check (Algebra.Product.instIsOpenImmersionSpecMap :
  ∀ (B' B C' C : Type u) [CommRing B'] [CommRing B] [CommRing C'] [CommRing C]
    [Algebra B' B] [Algebra C' C]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B)))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap C' C)))],
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (B' × C') (B × C)))))

#check (Algebra.FiniteType.QuasiFinite.prod :
  ∀ {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C],
    Algebra.FiniteType.QuasiFinite A B →
      Algebra.FiniteType.QuasiFinite A C →
        Algebra.FiniteType.QuasiFinite A (B × C))

