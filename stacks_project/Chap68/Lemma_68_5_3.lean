/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RepresentableConditions
import StacksCheckRecall

/-!
# Inheritance of conditions along representable morphisms

If `f : X ⟶ Y` is a representable morphism of algebraic spaces over a scheme `S`
and `Y` has one of the properties (β), (γ), (δ), (ε), or (θ) of Lemma 68.5.1,
then `X` has the same property.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.5.3 (1): Let `S` be a scheme. If `f : X ⟶ Y` is a representable
morphism of algebraic spaces over `S` and `Y` has property (β), then `X` has
property (β). -/

/- Lemma 68.5.3 (2): Let `S` be a scheme. If `f : X ⟶ Y` is a representable
morphism of algebraic spaces over `S` and `Y` is decent, then `X` is decent. -/

/- Lemma 68.5.3 (3): Let `S` be a scheme. If `f : X ⟶ Y` is a representable
morphism of algebraic spaces over `S` and `Y` is reasonable, then `X` is
reasonable. -/

/- Lemma 68.5.3 (4): Let `S` be a scheme. If `f : X ⟶ Y` is a representable
morphism of algebraic spaces over `S` and `Y` is very reasonable, then `X` is
very reasonable. -/

/- Lemma 68.5.3 (5): Let `S` be a scheme. If `f : X ⟶ Y` is a representable
morphism of algebraic spaces over `S` and `Y` is a scheme, then `X` is a scheme. -/

end AlgebraicGeometry.AlgebraicSpace
