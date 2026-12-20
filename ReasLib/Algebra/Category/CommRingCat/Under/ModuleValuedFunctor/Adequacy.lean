/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor

/-!
# Adequacy and linear adequacy

Given a functor from `A`-modules to a category with kernels, an object is adequate
if it is isomorphic to the kernel of the image of some module homomorphism.
Linear adequacy requires both modules in the presentation to be finite free.
These definitions specialize to module-valued functors using a specified
tensor-extension functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

variable (A : Type u) [CommRing A]
variable {𝓕 : Type v} [Category.{w} 𝓕] [HasZeroMorphisms 𝓕] [HasKernels 𝓕]

/-- An object of a category with kernels has an `A`-module kernel presentation along
an explicitly specified functor from `A`-modules. -/
def Adequate (underline : ModuleCat.{u} A ⥤ 𝓕) (F : 𝓕) : Prop :=
  ∃ (M N : ModuleCat.{u} A) (f : M ⟶ N),
    Nonempty (F ≅ kernel (underline.map f))

/-- An object has a finite-free `A`-module kernel presentation along an explicitly
specified functor from `A`-modules. -/
def LinearlyAdequate (underline : ModuleCat.{u} A ⥤ 𝓕) (F : 𝓕) : Prop :=
  ∃ (n m : ℕ)
    (f : ModuleCat.of A (Fin n → A) ⟶ ModuleCat.of A (Fin m → A)),
    Nonempty (F ≅ kernel (underline.map f))

namespace ModuleValuedFunctor

variable {A : CommRingCat.{u}}
variable [Category (ModuleValuedFunctor.{u, v} A)]
variable [HasZeroMorphisms (ModuleValuedFunctor.{u, v} A)]
variable [HasKernels (ModuleValuedFunctor.{u, v} A)]

/-- A module-valued functor has an `A`-module kernel presentation along a specified
functor into module-valued functors. -/
def Adequate (tensorExtension : ModuleCat.{u} A ⥤ ModuleValuedFunctor.{u, v} A)
    (F : ModuleValuedFunctor.{u, v} A) : Prop :=
  _root_.Adequate A tensorExtension F

/-- A module-valued functor has a finite-free `A`-module kernel presentation along a
specified functor into module-valued functors. -/
def LinearlyAdequate (tensorExtension : ModuleCat.{u} A ⥤ ModuleValuedFunctor.{u, v} A)
    (F : ModuleValuedFunctor.{u, v} A) : Prop :=
  _root_.LinearlyAdequate A tensorExtension F

end ModuleValuedFunctor
