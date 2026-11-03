/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite.EtaleNeighborhood
import StacksCheckRecall

/-!
# Étale localization splitting off a quasi-finite part

After an étale neighbourhood of a point of the target, a separated locally
finite type morphism of algebraic spaces that is quasi-finite at finitely many
source points, and is quasi-compact or has decent target, decomposes the
pullback into complementary clopen subspaces with finite restricted morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 76.33.1: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Let `y ∈ |Y|` and `x : Fin n → Points X` with
`Points.map f (x i) = y`. Assume that `f` is locally of finite type, `f` is
separated, `f` is quasi-finite at each `x i`, and `f` is quasi-compact or `Y`
is decent. Then there exists an étale morphism `(U, u) ⟶ (Y, y)` of pointed
algebraic spaces and a decomposition `U ×_Y X = W ⨿ V` into open and closed
subspaces such that `V ⟶ U` is finite, every point of the fibre of `|V| ⟶ |U|`
over `u` maps to some `x i`, and the fibre of `|W| ⟶ |U|` over `u` contains no
point mapping to any `x i`.

The formal fibre product is `pullback f φ ≅ X ×_Y U`. The identification
`W ⨿ V ≅ pullback f φ` is a colimit of the binary cofan of the clopen
immersions, and `V ⟶ U` is `iV ≫ pullback.snd f φ`. -/

/- The clopen étale neighbourhood decomposition when `f` is quasi-compact. -/

/- The clopen étale neighbourhood decomposition when `Y` is decent. -/

end AlgebraicGeometry.AlgebraicSpace
