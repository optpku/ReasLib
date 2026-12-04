/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Distance
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Variety.AffinePresentation

/-!
# Distance chains and affine-space presentations

This module collects distance chains on Noetherian schemes, finite-type morphisms
in the Noetherian setting, and presentations of schemes over a field by closed
immersions into affine space. A distance chain joins a closed subset to a point
by a zigzag of irreducible point closures.
-/

@[expose] public section

open Set TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
