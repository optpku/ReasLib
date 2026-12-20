/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Inertia.Relative
import Mathlib.Tactic.CrossRefAttribute

/-!
# Based relative- and absolute-inertia constructions

This leaf owns the based relative-inertia and absolute-inertia objects together
with their canonical forgetful based functors. Projection and underlying-functor
readouts live in `Based.Computations`.
-/

@[expose] public section

universe u v uX vX uY vY

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}

/-- Relative inertia of a based functor, packaged as a category over the same base. -/
@[stacks 034I "relative inertia over a base"]
def relativeInertia (F : X ⥤ᵇ Y) : BasedCategory.{vX, max uX vX} C :=
  BasedCategory.ofFunctor
    (CategoryTheory.RelativeInertia.projection F.toFunctor X.p)

/- Proof strategy: both sides map an inertia object and morphism through the source projection. -/

end BasedCategory
end CategoryTheory
