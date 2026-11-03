/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RepresentableSheaf
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

/- Lemma 80.3.11: if a presheaf `F` on schemes over `S` is a Zariski sheaf,
and an indexed family of fppf-sheaf subfunctors `H i` has algebraic-space-
representable inclusions and a coproduct map locally surjective for the fppf
topology, then `F` is an fppf sheaf. -/

