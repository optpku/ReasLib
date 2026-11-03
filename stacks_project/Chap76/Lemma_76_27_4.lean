/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Gorenstein.Composition
import StacksCheckRecall

/-!
# Composition of Gorenstein morphisms of algebraic spaces

Gorensteinness of morphisms of algebraic spaces is stable under composition,
pointwise and globally, when the fibres of both morphisms and of the composite
are locally Noetherian. Under a flatness hypothesis on the first factor it also
cancels, pointwise and on the image of that factor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 76.27.4 (1): Let `S` be a scheme. Let `f : X ⟶ Y` and `g : Y ⟶ Z`
be morphisms of algebraic spaces over `S` whose fibres, and the fibres of
`f ≫ g`, are locally Noetherian. If `f` is Gorenstein at `x` and `g` is
Gorenstein at `Points.map f x`, then `f ≫ g` is Gorenstein at `x`. -/

/- Lemma 76.27.4 (2): Let `S` be a scheme. Let `f : X ⟶ Y` and `g : Y ⟶ Z`
be morphisms of algebraic spaces over `S` whose fibres, and the fibres of
`f ≫ g`, are locally Noetherian. If `f` and `g` are Gorenstein, then
`f ≫ g` is Gorenstein. -/

/- Lemma 76.27.4 (3): Let `S` be a scheme. Let `f : X ⟶ Y` and `g : Y ⟶ Z`
be morphisms of algebraic spaces over `S` whose fibres, and the fibres of
`f ≫ g`, are locally Noetherian. If `f ≫ g` is Gorenstein at `x` and `f`
is flat at `x`, then `f` is Gorenstein at `x` and `g` is Gorenstein at
`Points.map f x`. -/

/- Lemma 76.27.4 (4): Let `S` be a scheme. Let `f : X ⟶ Y` and `g : Y ⟶ Z`
be morphisms of algebraic spaces over `S` whose fibres, and the fibres of
`f ≫ g`, are locally Noetherian. If `f ≫ g` is Gorenstein and `f` is
flat, then `f` is Gorenstein and `g` is Gorenstein at every point of the
image of `Points.map f`. The source's `f ∘ g` is a composition typo: the intended
composite is `f ≫ g`, as confirmed by the cited scheme lemma (48.25.6). -/

end AlgebraicGeometry.AlgebraicSpace
