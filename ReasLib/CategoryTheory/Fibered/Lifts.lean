/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Groupoid
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers

/-!
# Categories of lifts along a base morphism

For a functor `p : 𝒳 ⥤ 𝒮`, a base morphism `f : R ⟶ S`, and an object `x` of the
fibre `p.Fiber S`, the category `p.ObjectLift f x` has as objects the morphisms
`x' ⟶ x` lying over `f`, and as morphisms the fibre morphisms over `R` making the
over-triangle commute. The type `p.lifts f x` records isomorphism classes of this
category.
-/

@[expose] public section

universe v₁ u₁ v₂ u₂

open CategoryTheory

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

/-- The category of lifts of a fibre object `x` along a base morphism `f`. Objects are
arrows to `x` lying over `f`. -/
def ObjectLift (p : 𝒳 ⥤ 𝒮) {R S : 𝒮} (f : R ⟶ S) (x : p.Fiber S) : Type max u₂ v₂ :=
  { a : Over (Fiber.fiberInclusion.obj x) // p.IsHomLift f a.hom }

namespace ObjectLift

variable {p : 𝒳 ⥤ 𝒮} {R S : 𝒮} {f : R ⟶ S} {x : p.Fiber S}

/-- A lift is a total morphism lying over the given base arrow. -/
instance isHomLift (a : ObjectLift p f x) : p.IsHomLift f a.val.hom := a.property

/-- The domain object in the total category of a lift. -/
abbrev left (a : ObjectLift p f x) : 𝒳 := a.val.left

/-- The underlying total morphism of a lift. -/
abbrev hom (a : ObjectLift p f x) : a.left ⟶ Fiber.fiberInclusion.obj x := a.val.hom

/-- The domain of a lift, as an object of the fibre over the domain of `f`. -/
def domain (a : ObjectLift p f x) : p.Fiber R :=
  Fiber.mk (IsHomLift.domain_eq p f a.hom)

end ObjectLift

variable {p : 𝒳 ⥤ 𝒮} {R S : 𝒮} {f : R ⟶ S} {x : p.Fiber S}

namespace ObjectLift

variable {p : 𝒳 ⥤ 𝒮} {R S : 𝒮} {f : R ⟶ S} {x : p.Fiber S}

/-- Package a total morphism lying over `f` as an object of the lift category. -/
def ofHom (f : R ⟶ S) (x : p.Fiber S) {y : 𝒳}
    (φ : y ⟶ Fiber.fiberInclusion.obj x) [h : p.IsHomLift f φ] :
    ObjectLift p f x :=
  ⟨Over.mk φ, Over.mk_hom φ ▸ h⟩

end ObjectLift

end CategoryTheory.Functor
