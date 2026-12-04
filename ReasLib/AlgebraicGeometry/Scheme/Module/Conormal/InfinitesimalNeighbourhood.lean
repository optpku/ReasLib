/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.InfinitesimalNeighbourhood
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion

/-!
# Conormal sheaves and infinitesimal neighbourhoods

This module re-exports infinitesimal neighbourhoods of scheme immersions and
conormal sheaves of closed immersions. If `I` is the ideal sheaf of the closed
factor of an immersion, its `n`th infinitesimal neighbourhood is cut out by
`I^(n + 1)` inside the open through which it factors. The conormal sheaf of the
closed factor is compared with the cotangent sheaf `I / I²`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.InfinitesimalNeighbourhood

end AlgebraicGeometry.Scheme.Hom.InfinitesimalNeighbourhood
