/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.CohenMacaulay.Composition
import StacksCheckRecall

/-!
# Composition of Cohen--Macaulay morphisms of algebraic spaces

Cohen--Macaulayness of morphisms of algebraic spaces is stable under
composition, pointwise and globally, when the fibres of both morphisms and
of the composite are locally Noetherian. Under a flatness hypothesis on the
first factor it also cancels, pointwise and on the image of that factor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 76.26.4 (1): Let `S` be a scheme. Let `f : X ⟶ Y` and `g : Y ⟶ Z`
be morphisms of algebraic spaces over `S` whose fibres, and the fibres of
`f ≫ g`, are locally Noetherian. If `f` is Cohen--Macaulay at `x` and `g` is
Cohen--Macaulay at `Points.map f x`, then `f ≫ g` is Cohen--Macaulay at `x`. -/

/- Lemma 76.26.4 (2): Let `S` be a scheme. Let `f : X ⟶ Y` and `g : Y ⟶ Z`
be morphisms of algebraic spaces over `S` whose fibres, and the fibres of
`f ≫ g`, are locally Noetherian. If `f` and `g` are Cohen--Macaulay, then
`f ≫ g` is Cohen--Macaulay. -/

/- Lemma 76.26.4 (3): Let `S` be a scheme. Let `f : X ⟶ Y` and `g : Y ⟶ Z`
be morphisms of algebraic spaces over `S` whose fibres, and the fibres of
`f ≫ g`, are locally Noetherian. If `f ≫ g` is Cohen--Macaulay at `x` and `f`
is flat at `x`, then `f` is Cohen--Macaulay at `x` and `g` is Cohen--Macaulay
at `Points.map f x`. -/

/- Lemma 76.26.4 (4): Let `S` be a scheme. Let `f : X ⟶ Y` and `g : Y ⟶ Z`
be morphisms of algebraic spaces over `S` whose fibres, and the fibres of
`f ≫ g`, are locally Noetherian. If `f ≫ g` is Cohen--Macaulay and `f` is
flat, then `f` is Cohen--Macaulay and `g` is Cohen--Macaulay at every point
of the image of `Points.map f`. -/

end AlgebraicGeometry.AlgebraicSpace
