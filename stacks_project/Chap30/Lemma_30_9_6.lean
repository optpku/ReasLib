/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Neighborhood
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 30.9.6: let `X` be a locally Noetherian scheme, let `G` and `F` be coherent
`𝒪_X`-modules, and let `x : X`. Every morphism `G_x ⟶ F_x` is induced by a morphism between
the restrictions of `G` and `F` to some open neighborhood of `x`. -/

