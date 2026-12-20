/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.Over.CartesianMonoidal
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Stabilizer

/-!
# The stabilizer action on groupoid arrows

The stabilizer of a groupoid scheme acts on its arrow scheme over the target by groupoid
composition.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj MonoidalLeftAction

noncomputable section

-- The action uses definitionally equal slice and pullback objects in its morphism types.
set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.GroupoidScheme

variable {S : Scheme.{u}} (G : GroupoidScheme S)

/-- The arrow scheme of `G`, regarded as an object over `G.U` through the target map. -/
def arrowsOverTarget : Over G.U :=
  Over.mk G.t

/-- The structure map of `arrowsOverTarget G` is the target map of `G`. -/
theorem arrowsOverTarget_hom :
    (arrowsOverTarget G).hom = G.t := rfl

end AlgebraicGeometry.GroupoidScheme
