/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.FormalModification.BaseChange
import StacksCheckRecall

/-!
# Base change of formal modifications of locally Noetherian formal algebraic spaces
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FormalAlgebraicSpace
  CategoryTheory.Limits

noncomputable section

universe u

/- Lemma 88.24.4: let `S` be a scheme, and let `f : X ⟶ Y` be a morphism of
locally Noetherian formal algebraic spaces over `S` which is a formal
modification. Then for any adic morphism `g : Z ⟶ Y` of locally Noetherian
formal algebraic spaces, i.e. `AlgebraicSpace.representableByAlgebraicSpaces g`
in the sense of Definition 87.23.2, the base change `X ×_Y Z ⟶ Z`, i.e.
`pullback.snd f g`, is a formal modification. -/

/- If `IsPullback fst snd f g`, `f` is a formal modification, and `g` is adic,
i.e. `AlgebraicSpace.representableByAlgebraicSpaces g`, then the base-change
leg `snd` is a formal modification. -/

