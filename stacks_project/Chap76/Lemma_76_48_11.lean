/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Koszul.Locus
import StacksCheckRecall

/-!
# Koszul locus of a morphism of algebraic spaces over a triangle

In a commutative triangle of algebraic spaces `X ⟶ Y` over `Z` with both
structure maps flat and locally of finite presentation, the Koszul locus of
`f` is an open subspace of `X`, and formation of this open commutes with
arbitrary base change of the triangle.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 76.48.11 (1): Let `S` be a scheme. Consider a commutative triangle of
algebraic spaces over `S` given by `f : X ⟶ Y`, `p : X ⟶ Z`, and `q : Y ⟶ Z`
with `f ≫ q = p`. Assume that both `p` and `q` are flat and locally of finite
presentation. Then `(koszulLocus f).pointsSet` is the set of points of
`Points X` at which `f` is Koszul. -/

/- Lemma 76.48.11 (2): Let `S` be a scheme. Consider a commutative triangle of
algebraic spaces over `S` given by `f : X ⟶ Y`, `p : X ⟶ Z`, and `q : Y ⟶ Z`
with `f ≫ q = p`. Assume that both `p` and `q` are flat and locally of finite
presentation. For any morphism `g : Z' ⟶ Z` of algebraic spaces over `S`, if
`f' : X' ⟶ Y'` is the base change of `f` by `g`, then
`(koszulLocus f').pointsSet` is the inverse image of
`(koszulLocus f).pointsSet` under the projection `X' ⟶ X`. -/

end AlgebraicGeometry.AlgebraicSpace
