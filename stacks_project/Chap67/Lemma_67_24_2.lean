/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.LargeFields
import StacksCheckRecall

/-!
# Geometric points of large algebraically closed fields

Geometric points cover the underlying point space. Sufficiently large fields lift
points and detect surjectivity.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Cardinal

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.24.2 (1): as `k` ranges over all algebraically closed fields over
`S`, the geometric points of `Y` cover `|Y|`. -/

/- Lemma 67.24.2 (2): as `k` ranges over algebraically closed fields over `S`
with `#k ≥ lambda Y` and `#k > lambda X`, the geometric points of `Y` cover
`|Y|`. -/

/- Lemma 67.24.2 (3): for a geometric point `sbar : Spec k ⟶ S` with
`#k > lambda X`, the map `X(k) → |X_s|` is surjective, where `|X_s|` is the
fibre of `Points.base` at the image of `sbar`. -/

/- Lemma 67.24.2 (4): for a morphism `f : X ⟶ Y` of algebraic spaces over `S`
and a geometric point `sbar : Spec k ⟶ S` with `#k > lambda X`, the map
`X(k) → |X| ×_{|Y|} Y(k)` is surjective. -/

/- Lemma 67.24.2 (5): a morphism `f : X ⟶ Y` of algebraic spaces over `S` is
surjective if and only if `X(k) → Y(k)` is surjective for every algebraically
closed field `k` over `S` with `#k > lambda X` and `#k ≥ lambda Y`. -/

end AlgebraicGeometry.AlgebraicSpace
