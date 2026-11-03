/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.PairFiberMap
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 68.18.3: In the cartesian square (68.18.0.1) of algebraic spaces over a
scheme `S`, if `hZ : Z' ⟶ Z` is a morphism and `z' ∈ |Z'|` maps to `z`, then the
induced map `F_{x, z'} → F_{x, z}` is surjective. Here `W' = X ×_Y Z' = W ×_Z Z'`,
and the map is the restriction of `|W'| → |W|`. -/

