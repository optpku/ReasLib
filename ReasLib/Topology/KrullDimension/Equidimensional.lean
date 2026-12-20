/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Topology.KrullDimension
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Equidimensional topological spaces

This module owns equidimensionality formulated through the canonical family of irreducible
components and their topological Krull dimensions.
-/

@[expose] public section

universe u v

variable {X : Type u} [TopologicalSpace X]

namespace TopologicalSpace

/-- A space is equidimensional when all of its irreducible components have the same topological
Krull dimension. -/
@[stacks 0058]
class EquidimensionalSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Any two irreducible components have equal topological Krull dimension. -/
  topologicalKrullDim_eq (Z₁ Z₂ : irreducibleComponents X) :
    topologicalKrullDim Z₁ = topologicalKrullDim Z₂

end TopologicalSpace
