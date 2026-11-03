/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Limits.Types.Products
public import ReasLib.CategoryTheory.Linear.Functor
public import ReasLib.Algebra.Category.FGModuleCat.FiniteProducts

/-!
# The unique `R`-linear lift of a finite-product-preserving functor to types

A functor `L : C ⥤ Type v` from an `R`-linear category with finite products and a
zero object, with `L.obj 0` a singleton and `L` preserving finite products, lifts
uniquely to an `R`-linear functor `C ⥤ ModuleCat R` whose composite with the
forgetful functor is `L`.
-/

@[expose] public section

open CategoryTheory hiding Linear
open Limits ZeroObject

noncomputable section

universe u v w vL

namespace CategoryTheory.Functor

variable {C : Type w} [Category.{v} C] [Preadditive C] [HasBinaryProducts C]

/-- The sum map `M ⨯ M ⟶ M` sending a pair to the sum of its projections. -/
def sumHom (M : C) : M ⨯ M ⟶ M :=
  prod.fst + prod.snd

variable {R : Type u} [CommRing R]
variable [CategoryTheory.Linear R C] [HasFiniteProducts C] [HasZeroObject C]
variable (L : C ⥤ Type vL) [PreservesFiniteProducts L] [Unique (L.obj 0)]

/-- Addition on the values of a finite-product-preserving functor to types. -/
instance instAdd (M : C) : Add (L.obj M) where
  add x y :=
    L.map (sumHom M)
      ((asIso (prodComparison L M M)).inv
        ((Types.binaryProductIso (L.obj M) (L.obj M)).inv (x, y)))

/-- The zero element on the values of a finite-product-preserving functor to types. -/
instance instZero (M : C) : Zero (L.obj M) where
  zero := L.map (0 : (0 : C) ⟶ M) (default : L.obj 0)

/-- Negation on the values of a finite-product-preserving functor to types. -/
instance instNeg (M : C) : Neg (L.obj M) where
  neg x := L.map (-𝟙 M) x

/-- Scalar multiplication on the values of a finite-product-preserving functor to types. -/
instance instSMul (M : C) : SMul R (L.obj M) where
  smul r x := L.map (r • 𝟙 M) x

end CategoryTheory.Functor

variable {R : Type u} [CommRing R]

namespace FGModuleCat

end FGModuleCat

namespace ModuleCat

end ModuleCat
