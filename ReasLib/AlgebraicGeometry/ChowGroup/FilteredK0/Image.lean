/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.FilteredK0
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle.TwoPeriodic

/-!
# Coherent support filtrations and two-periodic homology

This module brings together relative Chow groups, the filtration of coherent
Grothendieck groups by support dimension, and the associated-cycle theory used
to study the homology sheaves of two-periodic complexes.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.Modules.GradedK0

variable {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)

end Scheme.Modules.GradedK0

namespace ChowGroup

open Scheme.Modules

variable {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)

end ChowGroup
end AlgebraicGeometry
