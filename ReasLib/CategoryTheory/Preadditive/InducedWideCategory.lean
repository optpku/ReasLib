/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Widesubcategory

/-!
# Preadditive induced wide categories

This file packages morphism properties that are closed under the additive operations of a
preadditive category. Such a property induces a preadditive structure on the corresponding
wide category, and its forgetful functor is additive.
-/

@[expose] public section

namespace CategoryTheory

universe v v' u₁ u₂

namespace MorphismProperty

variable {D : Type u₂} [Category.{v} D] [Preadditive D]

/-- A multiplicative morphism property is preadditive when it contains zero morphisms and is
closed under addition and negation. -/
class IsPreadditive (W : MorphismProperty D) : Prop extends W.IsMultiplicative where
  /-- Every zero morphism belongs to the property. -/
  zero_mem (W) (X Y : D) : W (0 : X ⟶ Y)
  /-- The property is closed under addition of parallel morphisms. -/
  add_mem (W) {X Y : D} {f g : X ⟶ Y} : W f → W g → W (f + g)
  /-- The property is closed under negation. -/
  neg_mem (W) {X Y : D} {f : X ⟶ Y} : W f → W (-f)

export IsPreadditive (zero_mem add_mem neg_mem)

namespace IsPreadditive

end IsPreadditive

end MorphismProperty

namespace InducedWideCategory

variable {C : Type u₁} {D : Type u₂} [Category.{v} D] [Preadditive D]
variable {F : C → D} {W : MorphismProperty D} [W.IsPreadditive]
variable {X Y : InducedWideCategory D F W}

/-- Addition of morphisms in an induced wide category is inherited from the ambient category. -/
instance homAdd : Add (X ⟶ Y) where
  add f g := ⟨f.hom + g.hom, W.add_mem f.property g.property⟩

/-- Negation of morphisms in an induced wide category is inherited from the ambient category. -/
instance homNeg : Neg (X ⟶ Y) where
  neg f := ⟨-f.hom, W.neg_mem f.property⟩

end InducedWideCategory

namespace WideSubcategory

variable {D : Type u₂} [Category.{v} D] [Preadditive D]
variable (W : MorphismProperty D) [W.IsPreadditive]

end WideSubcategory

end CategoryTheory
