/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Proper
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 30.26.4: in a cartesian diagram of schemes
`X' ⟶ X` over `S' ⟶ S`, if `f : X ⟶ S` is locally of finite type and a closed subset
`Z ⊆ X` is proper over `S`, then its inverse image in `X'` is proper over `S'`. -/

