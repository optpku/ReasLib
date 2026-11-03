/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.Flat.BaseChange
import StacksCheckRecall

/-!
# Base change of flat morphisms of locally Noetherian formal algebraic spaces
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FormalAlgebraicSpace
  CategoryTheory.Limits

noncomputable section

universe u

/- Lemma 88.13.6 (1): flatness is preserved by base change when the induced
morphism on reductions is locally of finite type. -/

/- Lemma 88.13.6 (2): the base change of a flat, locally of finite type
morphism is flat and locally of finite type. -/

