/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.SchemeComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.48.4 (1): if `f : X ⟶ Y` is a quasi-compact and quasi-separated morphism
of algebraic spaces over a scheme `S` and `g : W ⟶ Y` is étale, then
`W ×_Y Hom.normalization f` is the normalization of `W` in `W ×_Y X`. -/

/- Lemma 67.48.4 (2): for schemes over `S`, any relative-normalization
factorization is represented by and uniquely isomorphic to the scheme-level
relative normalization, compatibly with both factorization maps. -/

end AlgebraicGeometry.AlgebraicSpace
