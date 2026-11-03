/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.CodimensionZero
import StacksCheckRecall

/-!
# Codimension-zero points under flat morphisms of algebraic spaces

A flat morphism of algebraic spaces sends points of codimension `0` to points of
codimension `0`.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

/- Lemma 67.49.3: Let `S` be a scheme. Let `f : X ⟶ Y` be a flat morphism of
algebraic spaces over `S`. Then for `x ∈ |X|` we have: `x` has codimension `0`
in `X` implies `f(x)` has codimension `0` in `Y`.

A point of codimension `0` means `localRingDimAt _ = 0`, and `f(x)` is
`Points.map f x`. -/

/- The map on points induced by a flat morphism of algebraic spaces sends
codimension-`0` points of `X` into the codimension-`0` points of `Y`. -/

