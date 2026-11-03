/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.Points
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 70.5.1: Let `S` be a scheme. Let `X = lim_i X_i` be the limit of a
directed inverse system of algebraic spaces over `S` with affine transition
morphisms (Lemma 70.4.1). If each `X_i` is decent (for example quasi-separated,
by `instIsDecent_of_isQuasiSeparated`, or locally separated, by
`instIsDecent_of_isAbsolutelyLocallySeparated`) then `|X| = lim_i |X_i|` as
sets, as bijectivity of `Types.sectionOfCone (pointsFunctor.mapCone c)`. -/

