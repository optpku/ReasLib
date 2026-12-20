/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# The product-power functor on modules

For a commutative ring `R` and an index type `I`, `ModuleCat.piConst R I` sends an `R`-module
`M` to the product of copies of `M` indexed by `I`. It forms this product by taking the limit
of the constant diagram on the discrete category `Discrete I`. This functor preserves finite
colimits.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace ModuleCat

variable (R : Type u) [CommRing R]

/-- The product-power functor sends a module to a product of copies indexed by `I`. -/
noncomputable def piConst (I : Type u) : ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  Functor.const (Discrete I) ⋙ lim

/-- The product-power functor preserves finite colimits. -/
noncomputable instance piConst_preservesFiniteColimits (I : Type u) :
    PreservesFiniteColimits (piConst R I) :=
  comp_preservesFiniteColimits (Functor.const (Discrete I)) lim

end ModuleCat
