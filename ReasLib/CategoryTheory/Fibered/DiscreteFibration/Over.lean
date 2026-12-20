/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fibers of slice projections

The fiber of `Over.forget X` over `U` has the arrows `U ⟶ X` as its objects. This file owns the
conversion independently of representable presheaves and exposes the computation rules needed by
discrete-fibration arguments.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C]

/-- Read an object of the fiber of `Over.forget X` as its underlying arrow to `X`. -/
@[stacks 0043 "slice-fiber object as an arrow"]
def fiberToHom {X U : C} (a : (Over.forget X).Fiber U) : U ⟶ X :=
  eqToHom a.2.symm ≫ a.1.hom

/-- Regard an arrow `f : U ⟶ X` as the corresponding object in the fiber of `Over.forget X`. -/
@[stacks 0043 "arrow as a slice-fiber object"]
def homToFiber {X U : C} (f : U ⟶ X) : (Over.forget X).Fiber U :=
  ⟨Over.mk f, rfl⟩

end CategoryTheory.Over
