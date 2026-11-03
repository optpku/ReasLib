/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

universe u v

/- Lemma 65.8.4: for a scheme `S` and a family of algebraic spaces `F i` indexed by
`[Small.{u} I]`, the sheaf coproduct is an algebraic space. Surjective étale scheme
atlases `U i ⟶ F i` give a surjective étale atlas from their coproduct in `Over S`.
The universe bound ensures that this scheme coproduct is an object of `Over S`. -/

