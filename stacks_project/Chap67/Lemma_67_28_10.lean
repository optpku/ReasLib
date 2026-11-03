/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation.Diagonal
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

/- Lemma 67.28.10 (1): if `f : X ⟶ Y` is locally of finite type, then its
diagonal `pullback.diagonal f : X ⟶ X ×[Y] X` is locally of finite
presentation. -/

/- Lemma 67.28.10 (2): if `f : X ⟶ Y` is quasi-separated and locally of finite
type, then its diagonal `pullback.diagonal f : X ⟶ X ×[Y] X` is of finite
presentation. -/

