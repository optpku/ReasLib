/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal.Nodal

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 53.21.1: an at-worst-nodal relative-dimension-one morphism admits an
étale-local chart around a singular fibre point by the standard model
`Spec(ℤ[u, v, a]/(u v - a))` over `Spec(ℤ[a])`; the displayed right square is
cartesian and the chart contains a point over the given point of `X`. -/

