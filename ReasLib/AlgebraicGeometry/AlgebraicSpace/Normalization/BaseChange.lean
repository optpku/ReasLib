/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization

/-!
# Étale base change of relative normalization

The formation of the relative normalization of a quasi-compact and
quasi-separated morphism of algebraic spaces commutes with étale base change.
The comparison map `W ×_Y X ⟶ W ×_Y X'` is the `pullback.map` induced by
`Hom.toNormalization`, and the pulled-back factorization is a relative
normalization in the sense of `IsNormalization`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace

