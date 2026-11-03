/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Orbit
import StacksCheckRecall

/-!
# Invariant morphisms are constant on point-set orbits
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 83.5.3: in the situation of Definition 83.5.1, an `R`-invariant morphism
`φ : U ⟶ X` of algebraic spaces over `B` induces a map `|φ| : |U| → |X|` that is
constant on `R`-orbits in `|U|`. -/

/- An `R`-invariant morphism equalizes the two projections, so `|φ|` is constant along
a one-step `|R|`-edge. -/

