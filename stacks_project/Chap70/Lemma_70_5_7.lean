/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.CompactOpens
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 70.5.7: in Situation `70.5.5`, every quasi-compact open subspace `U ⊂ X`
of the directed affine inverse limit is the inverse image of a quasi-compact
open subspace `U_i ⊂ X_i` for some stage `i`. -/

