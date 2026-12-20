/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra

/-!
# Semilinear morphisms of chain differential graded algebras

This file owns morphisms of chain DGAs whose source and target have different scalar rings.
The scalar map is explicit, and the morphism records degreewise semilinearity together with
compatibility with the differential, unit, and homogeneous multiplication.
-/

@[expose] public section

noncomputable section

universe uR uS uT uA uB uC

namespace ChainDGAlgebra

variable {R : Type uR} {S : Type uS} {T : Type uT}
variable [CommRing R] [CommRing S] [CommRing T]

/-- A chain-DGA morphism semilinear along a specified homomorphism of scalar rings. -/
@[stacks 09PQ "semilinear morphism of chain differential graded algebras"]
structure SemilinearHom (sigma : R →+* S) (A : ChainDGAlgebra.{uR, uA} R)
    (B : ChainDGAlgebra.{uS, uB} S) where
  /-- The semilinear map on each homogeneous component. -/
  map (n : ℤ) : A.X n →ₛₗ[sigma] B.X n
  /-- The homogeneous maps commute with the chain differentials. -/
  map_d (n : ℤ) (x : A.X n) :
    map (n - 1) (A.d n x) = B.d n (map n x)
  /-- The degree-zero unit is preserved. -/
  map_one : map 0 A.one = B.one
  /-- Homogeneous multiplication is preserved. -/
  map_mul (n m : ℤ) (x : A.X n) (y : A.X m) :
    map (n + m) (A.mul n m x y) = B.mul n m (map n x) (map m y)

namespace SemilinearHom

variable {sigma : R →+* S} {tau : S →+* T}
variable {A : ChainDGAlgebra.{uR, uA} R}
variable {B : ChainDGAlgebra.{uS, uB} S}
variable {C : ChainDGAlgebra.{uT, uC} T}

/-- A semilinear chain-DGA morphism acts degreewise on homogeneous elements. -/
instance instCoeFun : CoeFun (SemilinearHom sigma A B)
    (fun _ ↦ ∀ n : ℤ, A.X n → B.X n) where
  coe f := fun n x ↦ f.map n x

/-- The identity function on one homogeneous component, regarded as semilinear along the
identity ring homomorphism. -/
def idMap (A : ChainDGAlgebra.{uR, uA} R) (n : ℤ) :
    A.X n →ₛₗ[RingHom.id R] A.X n :=
  LinearMap.id

/-- A semilinear chain-DGA morphism is degreewise surjective. -/
def Surjective (f : SemilinearHom sigma A B) : Prop :=
  ∀ n : ℤ, Function.Surjective (f.map n)

/-- A semilinear chain-DGA morphism is degreewise injective. -/
def Injective (f : SemilinearHom sigma A B) : Prop :=
  ∀ n : ℤ, Function.Injective (f.map n)

/-- A semilinear chain-DGA morphism is degreewise bijective. -/
def Bijective (f : SemilinearHom sigma A B) : Prop :=
  f.Injective ∧ f.Surjective

end SemilinearHom

end ChainDGAlgebra
