/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.Topology.Category.FinTopCat
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Compactness.Compact

/-!
# Finite orbits of discrete continuous actions of compact groups

The orbit class is the literal quotient by the native orbit relation. Compact
continuous orbit images are finite in the given discrete topology. Equivariant
maps act on orbit classes and restrict the supplied map to each orbit subtype.
-/

@[expose] public section
open CategoryTheory
open scoped FintypeCatDiscrete
noncomputable section
universe u
namespace CategoryTheory.DiscreteContAction.OrbitDecomposition

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {S} 

end CategoryTheory.DiscreteContAction.OrbitDecomposition
