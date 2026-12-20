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
# Morphisms of Cochain Differential Graded Algebras

This leaf owns concrete cochain-DGA morphisms and their category structure.
It is deliberately independent of module and enrichment constructions.
-/

@[expose] public section

universe u v w x

open CategoryTheory

variable {R : Type u} [CommRing R]

/-- Definition 22.3.2: a homomorphism of cochain differential graded algebras.  The source and
target carrier universes are independent. -/
@[stacks 061X]
structure CochainDGAlgebra.Hom
    (A : CochainDGAlgebra.{u, v} R) (B : CochainDGAlgebra.{u, w} R) where
  /-- The degreewise linear maps. -/
  map (n : ℤ) : A.X n →ₗ[R] B.X n
  /-- The degreewise maps commute with the differentials. -/
  comm_d (i j : ℤ) (h : (ComplexShape.up ℤ).Rel i j) :
    (B.toCochainComplex.d i j).hom.comp (map i) =
      (map j).comp (A.toCochainComplex.d i j).hom
  /-- The unit is preserved. -/
  map_one : map 0 A.one = B.one
  /-- Homogeneous multiplication is preserved. -/
  map_mul (n m : ℤ) (a : A.X n) (b : A.X m) :
    map (n + m) (A.mul n m a b) = B.mul n m (map n a) (map m b)

namespace CochainDGAlgebra.Hom

variable {A : CochainDGAlgebra.{u, v} R} {B : CochainDGAlgebra.{u, w} R}
  {C : CochainDGAlgebra.{u, x} R}

end CochainDGAlgebra.Hom

namespace CochainDGAlgebra

/-- The raw homomorphism structure acts degreewise on homogeneous elements. -/
instance instCoeFunHom {A : CochainDGAlgebra.{u, v} R}
    {B : CochainDGAlgebra.{u, w} R} :
    CoeFun (Hom A B) (fun _ ↦ ∀ n : ℤ, A.X n → B.X n) where
  coe f := fun n a ↦ f.map n a

end CochainDGAlgebra
