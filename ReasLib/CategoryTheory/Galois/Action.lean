/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Galois.Action

/-!
# The automorphism action of a finite-set-valued functor

A functor `F` to finite sets lifts to a functor to finite sets with an action of
`Aut F`. Each automorphism acts on `F.obj X` through its component at `X`, and
naturality makes each map `F.map f` equivariant.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.PreGaloisCategory

variable {C : Type u} [Category.{v} C] (F : C ⥤ FintypeCat.{w})

/-- A finite-valued functor induces a functor to finite sets equipped with the
canonical action of its automorphism group. -/
def finiteActionFunctor : C ⥤ Action FintypeCat.{w} (Aut F) where
  obj X := Action.FintypeCat.ofMulAction (Aut F) (F.obj X)
  map morphism := {
    hom := F.map morphism
    comm := fun automorphism ↦ (automorphism.asIso.hom.naturality morphism).symm
  }

end CategoryTheory.PreGaloisCategory
