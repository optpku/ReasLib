/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Left
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Composition of Derived Functors

Given a composable pair of functors `F : A ⥤ B` and `G : B ⥤ C` localized along
`S : MorphismProperty A` and `S' : MorphismProperty B`, this file constructs the canonical
comparison natural transformations between the total derived functor of the composite
`G ∘ F` and the composite of the individual total derived functors:

* on the right derived side, `R(G ∘ F) ⟶ RG ∘ RF'`, where `F' = F ⋙ S'.Q`;
* on the left derived side, `LG ∘ LF' ⟶ L(G ∘ F)`.

Both comparison morphisms are obtained from the universal property of the total derived
functor (`rightDerivedDesc` / `leftDerivedLift`), and each comes with a factorization lemma
recording the defining equation used to build it.

To assemble these comparisons, the file first records that `mapHomotopyCategory` is
functorial up to canonical isomorphism: applying it to a composite of additive functors
agrees with composing the induced functors on homotopy categories
(`mapHomotopyCategoryCompIso`), and applying it to a natural isomorphism of additive
functors yields a natural isomorphism of induced functors (`mapHomotopyCategoryIso`).

## Main definitions

* `mapHomotopyCategoryCompIso` — the canonical isomorphism
  `(F ⋙ G).mapHomotopyCategory ≅ F.mapHomotopyCategory ⋙ G.mapHomotopyCategory`.
* `mapHomotopyCategoryIso` — transport of a natural isomorphism of additive functors to
  the induced functors on homotopy categories.
* `RightDerived.Composition.comparison` — the comparison morphism
  `R(G ∘ F) ⟶ RG ∘ RF'`.
* `LeftDerived.Composition.comparison` — the comparison morphism
  `LG ∘ LF' ⟶ L(G ∘ F)`.

## Main results

* `RightDerived.Composition.comparison_fac` — the factorization property defining the
  right-derived comparison through the universal property of `R(G ∘ F)`.
* `LeftDerived.Composition.comparison_fac` — the factorization property defining the
  left-derived comparison through the universal property of `L(G ∘ F)`.

## Tags

stacks: 05T2
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

namespace Functor

open ComplexShape

section

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]

section HomotopyCategoryComp

variable [Preadditive A] [Preadditive B] [Preadditive C]

/-- The induced functors of a composite additive functor and of the iterated induced
functors agree on each object of the homotopy category. -/
private theorem mapHomotopyCategoryComp_obj_eq
    (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive] :
    ∀ (K : HomotopyCategory A (up ℤ)),
      ((F ⋙ G).mapHomotopyCategory (up ℤ)).obj K =
        (F.mapHomotopyCategory (up ℤ) ⋙ G.mapHomotopyCategory (up ℤ)).obj K := by
  rintro ⟨K⟩
  rfl

/-- The induced functors of a composite additive functor and of the iterated induced
functors agree on each morphism of the homotopy category. -/
private theorem mapHomotopyCategoryComp_map_eq
    (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive] :
    ∀ ⦃K L : HomotopyCategory A (up ℤ)⦄ (φ : K ⟶ L),
      ((F ⋙ G).mapHomotopyCategory (up ℤ)).map φ =
        (F.mapHomotopyCategory (up ℤ) ⋙ G.mapHomotopyCategory (up ℤ)).map φ := by
  rintro ⟨K⟩ ⟨L⟩ ⟨φ⟩
  rfl

/-- Applying `mapHomotopyCategory` to a natural isomorphism of additive functors yields the
corresponding isomorphism on homotopy categories. -/
noncomputable def mapHomotopyCategoryIso
    {F G : A ⥤ B} [F.Additive] [G.Additive] (e : F ≅ G) :
    F.mapHomotopyCategory (ComplexShape.up ℤ) ≅
      G.mapHomotopyCategory (ComplexShape.up ℤ) where
  hom := NatTrans.mapHomotopyCategory e.hom (up ℤ)
  inv := NatTrans.mapHomotopyCategory e.inv (up ℤ)
  hom_inv_id := by
    rw [← NatTrans.mapHomotopyCategory_comp]
    simpa using
      congrArg (fun α ↦ NatTrans.mapHomotopyCategory α (up ℤ)) (Iso.hom_inv_id e)
  inv_hom_id := by
    rw [← NatTrans.mapHomotopyCategory_comp]
    simpa using
      congrArg (fun α ↦ NatTrans.mapHomotopyCategory α (up ℤ)) (Iso.inv_hom_id e)

end HomotopyCategoryComp

section Right

variable (S : MorphismProperty A) (S' : MorphismProperty B) (F : A ⥤ B) (G : B ⥤ C)
variable [(F ⋙ G).HasRightDerivedFunctor S]
variable [(F ⋙ S'.Q).HasRightDerivedFunctor S]
variable [G.HasRightDerivedFunctor S']

end Right

section Left

variable (S : MorphismProperty A) (S' : MorphismProperty B) (F : A ⥤ B) (G : B ⥤ C)
variable [(F ⋙ G).HasLeftDerivedFunctor S]
variable [(F ⋙ S'.Q).HasLeftDerivedFunctor S]
variable [G.HasLeftDerivedFunctor S']

end Left

end

end Functor

end CategoryTheory
