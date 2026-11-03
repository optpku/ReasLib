/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Valuation
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

/- Lemma 37.18.2: if `y : X` lies over `t : S` and `x` is the generic point of an
irreducible component of the `s`-fiber of the reduced closure of `y`, then a valuation-spectrum
base change of `f : X ⟶ S` has a generic-fiber component above `y` whose reduced closure has
a closed-fiber component above `x`. -/

