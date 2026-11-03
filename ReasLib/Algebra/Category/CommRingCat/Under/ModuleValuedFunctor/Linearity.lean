/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor
public import Mathlib.Algebra.Category.ModuleCat.Descent

@[expose] public section

open CategoryTheory RingHom

universe u

namespace ModuleValuedFunctor

variable {A : CommRingCat.{u}} {F G : ModuleValuedFunctor.{u, u} A}

/-- A module-valued functor has flat base change when its canonical extension-of-scalars map is an
isomorphism for every flat morphism of algebras. -/
def HasFlatBaseChange (G : ModuleValuedFunctor.{u, u} A) : Prop :=
  ∀ {B B' : Under A} (f : B ⟶ B'), Flat f.right.hom →
    IsIso (((ModuleCat.extendRestrictScalarsAdj f.right.hom).homEquiv
      (G.obj B) (G.obj B')).symm (G.map f))

end ModuleValuedFunctor

