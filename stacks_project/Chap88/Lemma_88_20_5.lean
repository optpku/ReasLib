/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.RigEtale.BaseChange
import StacksCheckRecall

/-!
# Base change of rig-étale morphisms of locally Noetherian formal algebraic spaces
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FormalAlgebraicSpace
  CategoryTheory.Limits

universe u

/- Lemma 88.20.5: let `S` be a scheme, and let `f : X ⟶ Y` and `g : Z ⟶ Y` be
morphisms of locally Noetherian formal algebraic spaces over `S`. If `f` is
rig-étale and `g` is adic, i.e. `AlgebraicSpace.representableByAlgebraicSpaces g`
in the sense of Definition 87.23.2, then the base change `X ×_Y Z ⟶ Z`, i.e.
`pullback.snd f g`, is rig-étale. -/

/- If `IsPullback fst snd f g`, `f` is rig-étale, and `g` is adic, i.e.
`AlgebraicSpace.representableByAlgebraicSpaces g`, then the base-change leg
`snd` is rig-étale. -/

