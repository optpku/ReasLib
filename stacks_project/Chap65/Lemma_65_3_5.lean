/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.RepresentableSheaf
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 65.3.5: if `S` is a scheme, `F` and `G` are functors `(Over S)ᵒᵖ ⥤ Type u`
on `(Sch/S)_fppf`, and `a : F ⟶ G` is a representable transformation of functors, then
`G` being a sheaf for `Scheme.fppfTopology.over S` implies that `F` is a sheaf. -/

