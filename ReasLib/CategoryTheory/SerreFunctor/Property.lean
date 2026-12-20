/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.SerreFunctor.Structure
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The Serre property of an endofunctor

In a linear category over a field `k`, `Functor.IsSerre k F` says that the Hom
spaces are finite-dimensional, that `F` is a linear autoequivalence, and that
there exists a family of linear isomorphisms from `X ⟶ Y` to the dual of
`Y ⟶ F.obj X`, natural in both objects.

`Functor.IsSerreWith` takes the linear structure on the category explicitly.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A fixed endofunctor is a Serre functor when it is linear and an equivalence, all Hom spaces
are finite-dimensional, and one family of linear Hom-duality equivalences is natural in both
variables. -/
def IsSerre (k : Type w) [Field k] [CategoryTheory.Linear k C] (F : C ⥤ C) : Prop :=
  (∀ X Y : C, FiniteDimensional k (X ⟶ Y)) ∧
    F.Linear k ∧ F.IsEquivalence ∧
      ∃ c : ∀ X Y : C, (X ⟶ Y) ≃ₗ[k] Module.Dual k (Y ⟶ F.obj X),
        (∀ ⦃X X' Y : C⦄ (f : X' ⟶ X) (g : X ⟶ Y)
            (h : Y ⟶ F.obj X'),
          c X' Y (f ≫ g) h = c X Y g (h ≫ F.map f)) ∧
          (∀ ⦃X Y Y' : C⦄ (g : X ⟶ Y) (f : Y ⟶ Y')
            (h : Y' ⟶ F.obj X),
            c X Y' (g ≫ f) h = c X Y g (f ≫ h))

/-- The Serre property with a scalar action supplied explicitly rather than inferred. -/
def IsSerreWith {k : Type w} [Field k] (linear : CategoryTheory.Linear k C) (F : C ⥤ C) : Prop :=
  @IsSerre C _ _ k _ linear F

end CategoryTheory.Functor

end
