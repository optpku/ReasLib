/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.UniversalProperty
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.48.5 (1): if `f : X ⟶ Y` is a quasi-compact and quasi-separated morphism
of algebraic spaces over a scheme `S`, then the canonical factorization through
`Hom.normalization f` is a relative-normalization factorization. -/

/- Lemma 67.48.5 (2): if `f = g ≫ π` is a factorization of a quasi-compact and
quasi-separated morphism through an integral morphism `π : Z ⟶ Y`, then the unique
comparison `h : Hom.normalization f ⟶ Z` is the relative normalization of `Z` in
the source of `f`. -/

end AlgebraicGeometry.AlgebraicSpace
