/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModulePair
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Semilinear maps on tangent tensors

The transition map of a module-valued functor `F` along an algebra map
`B → B'` can be written as a semilinear map `F(B) → F(B')`.
A morphism of algebra-module pairs `(B, N) → (B', N')` thus induces a
semilinear map from `N ⊗[B] F(B)` to `N' ⊗[B'] F(B')` by tensoring
the map of the module coordinates with this transition.

## References

* Johan de Jong and the Stacks Project contributors, *The Stacks Project*,
  Adequate Modules, [Higher exts of adequate functors](https://stacks.math.columbia.edu/tag/06Z5).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct ZeroObject

universe u

namespace ModuleValuedFunctor

variable {A : CommRingCat.{u}}

/-- The semilinear map underlying the transition map of a module-valued functor. -/
noncomputable def mapSemilinear (F : ModuleValuedFunctor.{u, u} A)
    {B B' : Under A} (f : B ⟶ B') :
    F.obj B →ₛₗ[f.right.hom] F.obj B' :=
  (ModuleCat.semilinearMapAddEquiv f.right.hom (F.obj B) (F.obj B')).symm (F.map f)

/-- The semilinear tensor map induced by a morphism of algebra-module pairs. -/
noncomputable def tangentTensorMap (F : ModuleValuedFunctor.{u, u} A) {B B' : Under A}
    {N : ModuleCat.{u} B.right} {N' : ModuleCat.{u} B'.right}
    (f : ModulePair.Map B N B' N') :
    (N ⊗[B.right] F.obj B) →ₛₗ[f.base.right.hom] (N' ⊗[B'.right] F.obj B') :=
  TensorProduct.map f.linear (F.mapSemilinear f.base)

end ModuleValuedFunctor
