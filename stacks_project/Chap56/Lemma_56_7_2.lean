/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Reconstruction
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

/- Lemma 56.7.2: for Noetherian schemes `X` and `Y`, every equivalence between
coherent-module categories is induced, up to objectwise isomorphism, by pullback
along an isomorphism `f : Y ≅ X` followed by tensoring with an invertible module
`L` on `Y`. -/

