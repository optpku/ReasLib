/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Gorenstein.QuasiFinite

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 49.16.1: for a quasi-finite morphism `f : Y ⟶ X` of Noetherian
schemes and a relative dualizing sheaf `W`, the following are equivalent:
`f` is Gorenstein; `f` is flat with Gorenstein fibres; `f` is flat and
`W.module.obj` is invertible; and, locally on affine opens around every point of
`Y`, the induced section-ring map is flat and the presented relative dualizing
module is invertible. -/

