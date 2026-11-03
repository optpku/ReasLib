/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber.Action
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cartesian morphisms of fibred categories

This leaf owns preservation readouts and constructors for the cartesian morphisms in
`FiberedCategoryOver C`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe u v w vS

namespace CategoryTheory

open BasedFunctor
open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver

variable {X Y : FiberedCategoryOver C}

/- Proof strategy: unfold `toFunctor`, `toBasedFunctor`, and the locally induced hom property;
apply the stored preservation witness `F.property` to `φ` and `hφ`. -/

/- Proof strategy: normalize the displayed base arrow to the owner map, apply
`mapStronglyCartesian`, and transport back through the based-functor compatibility equation. -/

/- Proof strategy: unfold `toBasedFunctor` and `ofBasedFunctor`; the locally induced hom
constructor stores `G` as its object field. -/

end FiberedCategoryOver

end CategoryTheory
