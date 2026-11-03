/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.InfinitesimalNeighbourhood

/-!
# Smoothness from infinitesimal neighbourhoods

A locally finite-type morphism of algebraic spaces to a locally Noetherian
target is smooth above a closed subspace if its base changes to all
infinitesimal neighbourhoods of that subspace are smooth.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.InfinitesimalNeighbourhood

end AlgebraicGeometry.AlgebraicSpace.Hom.InfinitesimalNeighbourhood
