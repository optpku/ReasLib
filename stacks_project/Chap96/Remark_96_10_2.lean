/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Localization

/-!
# Remark 96.10.2

If `f : X ⟶ Y` is a 1-morphism of categories fibred in groupoids over
`(Sch/S)_fppf`, `X` and `Y` are represented by algebraic spaces `F` and `G`,
and the induced morphism `F ⟶ G` is étale, then the two stacked squares of
ringed topoi with horizontal edges `f_small`, `f`, `f_small` and vertical edges
`i_F`, `π_F` on the left and `i_G`, `π_G` on the right commute.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.GroupoidsOver
open CategoryTheory.Functor FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

variable {S : Scheme.{u}}
variable {X Y : GroupoidsOver S} (f : X ⟶ Y)
variable {F G : AlgebraicSpace S}  

variable [HasSheafify (AlgebraicSpace.smallEtaleTopology F) (Type u)]
variable [HasSheafify (AlgebraicSpace.smallEtaleTopology G) (Type u)]

