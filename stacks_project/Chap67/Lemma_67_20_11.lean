/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.Diagonal
import StacksCheckRecall

/-!
# Affine permanence for morphisms of algebraic spaces

An affine composite of algebraic spaces may be cancelled when the second map
has affine or separated relative diagonal. In particular, morphisms from
affine schemes into spaces with affine absolute diagonal, or into absolutely
separated spaces, are affine.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Affine

/- Lemma 67.20.11 (1): if `g : X ⟶ Y` is a morphism of algebraic spaces over
`B`, `X` is affine over `B`, and the relative diagonal
`pullback.diagonal f : Y ⟶ pullback f f` is affine, then `g` is affine. -/

/- Lemma 67.20.11 (2): if `g : X ⟶ Y` is a morphism of algebraic spaces over
`B`, `X` is affine over `B`, and `Y` is separated over `B`, then `g` is
affine. -/

/- Lemma 67.20.11 (3): a morphism from an affine scheme, viewed as an affine
algebraic space, to an algebraic space with affine diagonal over `⊤_ Scheme`
in the sense of `extendBaseTerminal` from Definition 66.3.1 is affine. -/

/- Lemma 67.20.11 (4): a morphism from an affine scheme, viewed as an affine
algebraic space, to an absolutely separated algebraic space is affine. -/

end Affine

end AlgebraicGeometry.AlgebraicSpace
