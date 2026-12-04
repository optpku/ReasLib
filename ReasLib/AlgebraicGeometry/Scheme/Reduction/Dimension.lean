/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.Reduction.Over
public import ReasLib.AlgebraicGeometry.Scheme.Reduction.UniversalHomeomorphism

/-!
# Reduction and Krull dimension

This module re-exports reduction over a base, the universal homeomorphism from
a scheme's reduction to the scheme, and topological Krull dimension. The
reduction has the same topological Krull dimension as the original scheme,
since a homeomorphism preserves chains of irreducible closed subsets.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
