/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.NoetherNormalization

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 33.18.4: let `f : X ⟶ S` be a finite type morphism of affine schemes and let
`x : X`. If `r` is the dimension of the relative tangent space at `x`, then `f` factors through
relative affine `r`-space over `S` by a morphism that is unramified at `x`. -/

