/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Variety
public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.AlgebraicGeometry.WeilCohomology.MotivicRealization

/-!
# Imports for classical axioms of motivic realization

This module re-exports the motivic realization interface, varieties, and
equidimensionality. Equidimensionality expresses that all irreducible
components have the same Krull dimension, as used in dimension-dependent
formulations of the cohomological axioms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v

namespace WeilCohomology.MotivicRealization.ClassicalCore

end WeilCohomology.MotivicRealization.ClassicalCore
