/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Types.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Basic
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import ReasLib.CategoryTheory.Cofibered.InGroupoids
public import ReasLib.CategoryTheory.Cofibered.Fiber

/-!
# Fiberwise isomorphism-class functors of cofibered categories

A category cofibered in groupoids `p : F ⥤ C` determines a covariant functor sending `U` to the
isomorphism classes of the fibre `p.Fiber U`, with action by pushforward. A morphism of cofibered
categories induces a natural transformation of these functors.
-/

@[expose] public section

universe u v uF vF

namespace CategoryTheory

open Opposite
open Functor Fiber
open scoped BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {F : Type uF} [Category.{vF} F]

variable {X Y : CofiberedCategoryOver.Groupoids.{u, v, uF, vF} C}

end CategoryTheory
