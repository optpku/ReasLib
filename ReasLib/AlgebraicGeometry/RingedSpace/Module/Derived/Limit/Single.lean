/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Limit.BasisComparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Presheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Limit
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Compatibility
public import ReasLib.Topology.Opens.Basis
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basiswise-acyclic limits of module sheaves

This file specializes the reusable ringed-site hypotheses for a sequential system of module
sheaves to the opens site of a ringed space.  The public surface retains `Opens.IsBasis`; proofs
can pass to the generic site formulation through the canonical `Opens.IsBasis.hasEnoughObjects`
bridge.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Limit.Single

variable {X : RingedSpace.{u}}

namespace Comparison

end Comparison

end AlgebraicGeometry.RingedSpace.ModuleDerived.Limit.Single

end
