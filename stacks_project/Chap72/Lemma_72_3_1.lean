/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite.GenericPoints

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 72.3.1 (1): Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Assume `f` is locally of finite type and `Y` is
locally Noetherian. Let `y` be a point of `|Y|` of codimension `≤ 1`. If every
codimension-zero point `x` of `|X|` has residue-field transcendence degree of
`x / f(x)` equal to `0`, then `f` is quasi-finite at every point of `|X|`
lying over `y`. -/

/- Lemma 72.3.1 (2): Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Assume `f` is locally of finite type and `Y` is
locally Noetherian. Let `y` be a point of `|Y|` of codimension `≤ 1`. If every
codimension-zero point `x` of `|X|` with `f(x) ⤳ y` has residue-field
transcendence degree of `x / f(x)` equal to `0`, then `f` is quasi-finite at
every point of `|X|` lying over `y`. -/

/- Lemma 72.3.1 (3): Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Assume `f` is locally of finite type and `Y` is
locally Noetherian. Let `y` be a point of `|Y|` of codimension `≤ 1`. If `f`
is quasi-finite at every codimension-zero point of `|X|`, then `f` is
quasi-finite at every point of `|X|` lying over `y`. -/

/- Lemma 72.3.1 (4): Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Assume `f` is locally of finite type and `Y` is
locally Noetherian. Let `y` be a point of `|Y|` of codimension `≤ 1`. If `f`
is quasi-finite at a dense set of points of `|X|`, then `f` is quasi-finite at
every point of `|X|` lying over `y`. -/

end AlgebraicGeometry.AlgebraicSpace
