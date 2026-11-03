/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Definition 78.8.1 (1): an action of a group algebraic space `G` on an algebraic space
over `B` is a module object for `G.X` in the cartesian monoidal slice `Over B`. -/
@[stacks 043Q] #check (AlgebraicGeometry.GroupAlgebraicSpace.Action :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B), Type (u + 1))

/- Definition 78.8.1 (2): a morphism of algebraic spaces over `B` is `G`-equivariant if and
only if it is a map of `G(T)`-sets on scheme-valued points. -/

