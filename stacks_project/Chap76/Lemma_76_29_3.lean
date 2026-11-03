/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Fiber.GeometricallyReduced
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 76.29.3: Let `S` be a scheme. Let `f : X ⟶ Y` and `g : Y' ⟶ Y` be morphisms
of algebraic spaces over `S`. Denote `f' : X' ⟶ Y'` the base change of `f` by `g`.
Then the locus in `|Y'|` of points whose fibre under `f'` is geometrically reduced
equals the inverse image under `Points.map g` of the corresponding locus in `|Y|`. -/

