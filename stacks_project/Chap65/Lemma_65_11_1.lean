/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSurjective
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

/- Lemma 65.11.1: let `S` be a scheme contained in `Sch_fppf`. Let `F` be a sheaf
on `(Sch/S)_fppf` such that there exists `U` in `Ob((Sch/S)_fppf)` and a map
`U ⟶ F` which is representable, surjective, and étale. Then `F` is an algebraic
space. -/

