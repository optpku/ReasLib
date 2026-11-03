/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.NoetherNormalization

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 33.18.1: let `f : X ⟶ S` be a morphism of schemes, let `x : X`, and let `V` be an
affine open neighborhood of `f x`. If `f` is locally of finite type and
`f.fiberDimensionAt x = (d : WithBot ℕ∞)`, then there exists an affine open neighborhood `U` of
`x` inside `f ⁻¹ᵁ V` and a factorization of the restriction `U.toScheme ⟶ V.toScheme` through
relative affine `d`-space over `V.toScheme` such that the map to affine space is quasi-finite. -/

