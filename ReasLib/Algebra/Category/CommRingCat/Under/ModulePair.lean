/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Morphisms of algebra-module pairs

A morphism from `(B, N)` to `(B', N')` consists of an `A)-algebra map
`B → B'` and a module map `N → N'` semilinear over it. At a fixed algebra,
ordinary linear maps give pair morphisms over the identity.

The module equips a module over a commutative ring with the corresponding right
action and defines the underlying function on trivial square-zero extensions.
That function applies the algebra map to the ring coordinate and the semilinear
map to the square-zero coordinate.

## References

* Johan de Jong and the Stacks Project contributors, *The Stacks Project*,
  Adequate Modules, [Higher exts of adequate functors](https://stacks.math.columbia.edu/tag/06Z5).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct ZeroObject

universe u

/-- Morphisms between an algebra-module pair `(B, N)` and `(B', N')`. -/
structure ModulePair.Map {A : CommRingCat.{u}} (B : Under A) (N : ModuleCat.{u} B.right)
    (B' : Under A) (N' : ModuleCat.{u} B'.right) where
  /-- The morphism of `A`-algebras. -/
  base : B ⟶ B'
  /-- The map of modules, semilinear over the map of algebras. -/
  linear : N →ₛₗ[base.right.hom] N'

namespace ModulePair.Map

variable {A : CommRingCat.{u}} {B B' B'' : Under A}
variable {N : ModuleCat.{u} B.right} {N' : ModuleCat.{u} B'.right}
variable {N'' : ModuleCat.{u} B''.right}

/-- The identity morphism of an algebra-module pair. -/
def id (B : Under A) (N : ModuleCat.{u} B.right) : ModulePair.Map B N B N where
  base := 𝟙 B
  linear := LinearMap.id

/-- A linear map at a fixed algebra gives a morphism of algebra-module pairs. -/
def ofLinear {B : Under A} {N N' : ModuleCat.{u} B.right} (f : N ⟶ N') :
    ModulePair.Map B N B N' where
  base := 𝟙 B
  linear := {
    toFun := f
    map_add' := f.hom.map_add
    map_smul' := f.hom.map_smul }

end ModulePair.Map

namespace ModulePairFunctor

variable {A : CommRingCat.{u}}

namespace Hom

end Hom

end ModulePairFunctor

namespace ModulePair

variable {A : CommRingCat.{u}}

/-- The canonical right action of a commutative ring on one of its modules. -/
instance instModuleMulOpposite (R : CommRingCat.{u}) (M : ModuleCat.{u} R) :
    Module Rᵐᵒᵖ M :=
  Module.compHom M ((RingHom.id R).fromOpposite fun x y => mul_comm x y)

/-- The underlying function of the square-zero map associated to a pair morphism. -/
def squareZeroMapFun {B B' : Under A} {N : ModuleCat.{u} B.right}
    {N' : ModuleCat.{u} B'.right} (f : ModulePair.Map B N B' N')
    (x : TrivSqZeroExt B.right N) : TrivSqZeroExt B'.right N' :=
  (f.base.right x.1, f.linear x.2)

end ModulePair
