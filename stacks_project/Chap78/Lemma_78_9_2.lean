/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PseudoTorsor
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ModObj

universe u

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)
  (X : GroupAlgebraicSpace.Action G)

/- Lemma 78.9.2 (1): The algebraic space `X` is a pseudo `G`-torsor if and only if
for every scheme `T` over `B` the set `X(T)` is empty or the action of `G(T)` on
`X(T)` is simply transitive. -/

variable [CategoryTheory.Mod.IsPseudoTorsor X]

/- Lemma 78.9.2 (2): A pseudo `G`-torsor `X` is trivial if and only if the morphism
`X ⟶ B` has a section. -/

