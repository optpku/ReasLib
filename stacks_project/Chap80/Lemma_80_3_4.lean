/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RepresentableSheaf
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 80.3.4: if `S` is a scheme, `F` and `G` are functors `(Over S)ᵒᵖ ⥤ Type u`
on `(Sch/S)_fppf`, and `a : F ⟶ G` is representable by algebraic spaces, then
`G` being a sheaf for `Scheme.fppfTopology.over S` implies that `F` is a sheaf. -/

