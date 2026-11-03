/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.PointClosure
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 70.5.4 (1): Let `S` be a scheme. Let `X = lim_i X_i` be the limit of a
directed inverse system of algebraic spaces over `S` with affine transition
morphisms (Lemma 70.4.1). Let `x ∈ |X|` with images `x_i ∈ |X_i|`. If each
`X_i` is decent, then `closure {x} = lim_i closure {x_i}` as sets, as
membership in `PointClosure.closedSubset` along the cone projections. -/

/- Lemma 70.5.4 (2): With the same notation and assumptions, the equality
`closure {x} = lim_i closure {x_i}` also holds as algebraic spaces after
endowing both sides with the reduced induced structure, as
`Nonempty (IsLimit (pointClosureCone D c x))` with apex
`PointClosure.space x`. -/

