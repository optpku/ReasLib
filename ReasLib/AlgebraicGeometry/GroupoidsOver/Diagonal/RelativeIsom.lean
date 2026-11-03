/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subfunctor.Equalizer
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Diagonal.Isom

/-!
# Relative automorphism presheaf as a kernel of `isomMap`

For a morphism of groupoid fibrations, `Isom_{X/Y}(x, x)` is the kernel of
`Isom_X(x, x) ⟶ Isom_Y(f(x), f(x))` at the identity section.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Functor
open FiberedCategoryOver.Groupoids
open scoped Bicategory CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.FiberedCategoryOver.Groupoids.Hom.diagonal

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

end CategoryTheory.FiberedCategoryOver.Groupoids.Hom.diagonal
