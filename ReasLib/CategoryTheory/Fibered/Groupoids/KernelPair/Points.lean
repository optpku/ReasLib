/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory
public import ReasLib.CategoryTheory.Fibered.Fiber.Hom
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Points of the kernel pair of a map from a presheaf

The value at a base object consists of two presheaf elements and a vertical
isomorphism between their images. Restriction factors the given isomorphism
through the actual image arrows using the supplied groupoid-fibration property.
The value universe is the morphism universe of the base, independently of its
object universe.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Bicategory

noncomputable section

universe u v w

namespace CategoryTheory.FiberedCategoryOver.Groupoids

variable {C : Type u} [Category.{v} C]

namespace PresheafKernelPair

variable (P : Cᵒᵖ ⥤ Type v)
variable {X : FiberedCategoryOver.Groupoids.{u, v, max u v, v} C}

/-- A vertical map is determined by its composite with any arrow in a groupoid fibration. -/
theorem fiberHom_ext {T : C} {x y : X.p.Fiber T} {z : X.total}
    (α β : x ⟶ y) (φ : y.1 ⟶ z) (h : α.1 ≫ φ = β.1 ≫ φ) : α = β := by
  apply Functor.Fiber.hom_ext
  letI : X.p.IsHomLift (𝟙 (X.p.obj y.1)) α.1 := y.2.symm ▸ α.2
  letI : X.p.IsHomLift (𝟙 (X.p.obj y.1)) β.1 := y.2.symm ▸ β.2
  exact Functor.IsCartesian.ext X.p (X.p.map φ) φ α.1 β.1 h

end PresheafKernelPair
end CategoryTheory.FiberedCategoryOver.Groupoids
