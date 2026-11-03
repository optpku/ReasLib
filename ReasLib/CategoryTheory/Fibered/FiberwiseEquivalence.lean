/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.FiberwiseEquivalence
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber

/-!
# Fiberwise criteria for morphisms of fibred categories

A cartesian functor between fibred categories is faithful, fully faithful, or an equivalence over
the base precisely when its restrictions to the fibers have the corresponding property.  These
criteria are intrinsic to fibred categories; no groupoid hypothesis and no choice of cleavage is
needed.

The total and fiberwise criteria are kept atomic so applications can use only the strength they
need. In a fixed owner bicategory, the primary equivalence conclusion is an actual
`Bicategory.Equivalence` whose forward `1`-morphism is the supplied morphism. The
`BasedFunctor.IsEquivalence` conclusion is the property/typeclass bridge for a fixed morphism
whose source and target must cross owner universes.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver

variable {X Y : FiberedCategoryOver C}

end FiberedCategoryOver

end CategoryTheory
