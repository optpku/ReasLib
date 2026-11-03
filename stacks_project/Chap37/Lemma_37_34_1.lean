/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation.Affine
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

/- Lemma 37.34.1: an affine finitely presented morphism `f : X ⟶ S` is obtained from
a finite-type morphism `D.toSi : D.W ⟶ S₀` between affine schemes by the cartesian square
whose other maps are `D.toW : X ⟶ D.W` and `π : S ⟶ S₀`, with `S₀` of finite type over
`Spec ℤ`. -/

