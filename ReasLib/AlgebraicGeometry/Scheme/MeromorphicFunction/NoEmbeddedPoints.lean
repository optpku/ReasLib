/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.EmbeddedPoints.GenericPoints
public import ReasLib.AlgebraicGeometry.Scheme.MeromorphicFunction.FiniteComponents

/-!
# Meromorphic functions on locally Noetherian schemes without embedded points

The absence of embedded points identifies the weakly associated points with generic points
well enough to specialize the finite-component description of meromorphic functions.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.MeromorphicFunction.NoEmbeddedPoints

end AlgebraicGeometry.Scheme.MeromorphicFunction.NoEmbeddedPoints
