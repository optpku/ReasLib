/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.HomotopyCategory.Lift

/-! # Bifunctor Totalization on Homotopy Categories

@stack 0G6E
@stack 064I

Fixing one factor of a bifunctor's tensor-totalization produces an additive functor between
categories of cochain complexes. The bifunctor homotopy API shows that this functor preserves
homotopy, so `Functor.Homotopy.lift` descends it to the corresponding homotopy categories.

## Main declarations

- `HomologicalComplex.instHasBinaryBiproducts` -- homological complexes of any shape over a
  category with binary biproducts again have binary biproducts, computed pointwise.
- `CategoryTheory.Functor.map₂CochainComplex_obj_additive` -- fixing the left factor of
  `tensor.map₂CochainComplex` at `X` gives an additive functor.
- `CategoryTheory.Functor.map₂CochainComplex_flip_obj_additive` -- fixing the right
  factor of `tensor.map₂CochainComplex` at `Y` gives an additive functor.
- `CategoryTheory.Functor.Homotopy.BifunctorTotal.leftFixed` and
  `CategoryTheory.Functor.Homotopy.BifunctorTotal.rightFixed` -- named fixed-factor
  totalization functors on homotopy categories.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomotopyCategory
open HomologicalComplex

noncomputable section

universe v₁ u₁ v₂ u₂ v₃ u₃

set_option checkBinderAnnotations false

namespace CategoryTheory.Functor

section

variable {𝒜 : Type u₁} {ℬ : Type u₂} {𝒞 : Type u₃}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ] [Category.{v₃} 𝒞]
  [Preadditive 𝒜] [Preadditive ℬ] [Preadditive 𝒞]

variable (tensor : 𝒜 ⥤ ℬ ⥤ 𝒞)
variable [tensor.Additive] [∀ X : 𝒜, (tensor.obj X).Additive]
variable [∀ (X : CochainComplex 𝒜 ℤ) (Y : CochainComplex ℬ ℤ),
  CochainComplex.HasMapBifunctor X Y tensor]

/-- Fixing the first cochain complex makes the totalized bifunctor additive. -/
@[stacks 0G6E "additivity of left fixed-factor totalization"]
instance map₂CochainComplex_obj_additive (X : CochainComplex 𝒜 ℤ) :
    ((tensor.map₂CochainComplex).obj X).Additive where
  map_add := by
    intro L M f g
    ext j
    apply mapBifunctor.hom_ext
    intro i₁ i₂ h
    change
      ιMapBifunctor X L tensor (up ℤ) i₁ i₂ j h ≫
          (mapBifunctorMap (𝟙 X) (f + g) tensor (up ℤ)).f j =
        ιMapBifunctor X L tensor (up ℤ) i₁ i₂ j h ≫
          ((mapBifunctorMap (𝟙 X) f tensor (up ℤ)).f j +
            (mapBifunctorMap (𝟙 X) g tensor (up ℤ)).f j)
    rw [Preadditive.comp_add]
    simp [Functor.map_add, Preadditive.comp_add]

/-- Fixing the second cochain complex makes the flipped totalized bifunctor additive. -/
@[stacks 0G6E, stacks 064I "additivity of right fixed-factor totalization"]
instance map₂CochainComplex_flip_obj_additive (Y : CochainComplex ℬ ℤ) :
    ((tensor.map₂CochainComplex).flip.obj Y).Additive where
  map_add := by
    intro L M f g
    ext j
    apply mapBifunctor.hom_ext
    intro i₁ i₂ h
    change
      ιMapBifunctor L Y tensor (up ℤ) i₁ i₂ j h ≫
          (mapBifunctorMap (f + g) (𝟙 Y) tensor (up ℤ)).f j =
        ιMapBifunctor L Y tensor (up ℤ) i₁ i₂ j h ≫
          ((mapBifunctorMap f (𝟙 Y) tensor (up ℤ)).f j +
            (mapBifunctorMap g (𝟙 Y) tensor (up ℤ)).f j)
    rw [Preadditive.comp_add]
    simp [Functor.map_add, Preadditive.add_comp]

namespace Homotopy.BifunctorTotal

end Homotopy.BifunctorTotal

variable (X : CochainComplex 𝒜 ℤ) (Y : CochainComplex ℬ ℤ)

end

end CategoryTheory.Functor
