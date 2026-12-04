/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Topology.Limit
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CoherentBounded
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
public import ReasLib.CategoryTheory.InverseSystem.Positive.ModuleCat.Limits

/-!
# Derived and inverse-limit tools for compact-support cohomology

This module re-exports derived global sections and the comparison between the
derived category of quasicoherent modules and the ambient derived category
with quasicoherent cohomology, together with the bounded coherent interface.
It also exports the limit topology for diagrams of discrete modules and linear
projection results for inverse systems indexed by the positive integers.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.Cohomology

end AlgebraicGeometry.Scheme.ModuleDerived.Cohomology

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
