/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.MorphismComparison
public import stacks_project.Chap96.«96_10_3_3_Comparison»

/-!
# Comparison square of ringed topoi for a morphism of representing algebraic spaces

A 1-morphism `f : X ⟶ Y` of categories fibred in groupoids over `(Sch/S)_fppf`,
with `X` and `Y` represented by algebraic spaces `F` and `G`, induces a
commutative square of ringed topoi with edges `f`, `π_F`, `π_G`, and `f_small`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open Opposite FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

variable {X Y : GroupoidsOver S} {F G : AlgebraicSpace S}
variable   (f : X ⟶ Y)

variable [HasSheafify (AlgebraicSpace.smallEtaleTopology F) (Type u)]
variable [HasSheafify (AlgebraicSpace.smallEtaleTopology G) (Type u)]

end AlgebraicGeometry.GroupoidsOver
