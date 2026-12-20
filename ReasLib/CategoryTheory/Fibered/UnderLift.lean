/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Groupoid
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers

/-!
# Fibered categories of lifts along a base morphism

For a functor `p : 𝒳 ⥤ 𝒮`, a base morphism `f : U ⟶ V`, and a fibre object `x`
over `U`, the category `p.UnderLift f x` has as objects the morphisms `x ⟶ x'`
lying over `f`, and as morphisms the fibre morphisms over `V` making the
under-triangle commute.
-/

@[expose] public section

universe v₁ u₁ v₂ u₂

open CategoryTheory

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

/-- The category of lifts of a fibre object `x` along a base morphism `f`. Objects are
arrows out of `x` lying over `f`. -/
def UnderLift (p : 𝒳 ⥤ 𝒮) {U V : 𝒮} (f : U ⟶ V) (x : p.Fiber U) : Type max u₂ v₂ :=
  { a : Under (Fiber.fiberInclusion.obj x) // p.IsHomLift f a.hom }

namespace UnderLift

variable {p : 𝒳 ⥤ 𝒮} {U V : 𝒮} {f : U ⟶ V} {x : p.Fiber U}

/-- A lift is a total morphism lying over the given base arrow. -/
instance isHomLift (a : UnderLift p f x) : p.IsHomLift f a.val.hom := a.property

/-- The codomain object in the total category of a lift. -/
abbrev right (a : UnderLift p f x) : 𝒳 := a.val.right

/-- The underlying total morphism of a lift. -/
abbrev hom (a : UnderLift p f x) : Fiber.fiberInclusion.obj x ⟶ a.right := a.val.hom

/-- The codomain of a lift, as an object of the fibre over the codomain of `f`. -/
def codomain (a : UnderLift p f x) : p.Fiber V :=
  Fiber.mk (IsHomLift.codomain_eq p f a.hom)

end UnderLift

variable {p : 𝒳 ⥤ 𝒮} {U V : 𝒮} {f : U ⟶ V} {x : p.Fiber U}

namespace UnderLift

variable {p : 𝒳 ⥤ 𝒮} {U V : 𝒮} {f : U ⟶ V} {x : p.Fiber U}

/-- Package a total morphism lying over `f` as an object of the lift category. -/
def ofHom (f : U ⟶ V) (x : p.Fiber U) {y : 𝒳}
    (φ : Fiber.fiberInclusion.obj x ⟶ y) [h : p.IsHomLift f φ] :
    UnderLift p f x :=
  ⟨Under.mk φ, Under.mk_hom φ ▸ h⟩

end UnderLift

end CategoryTheory.Functor
