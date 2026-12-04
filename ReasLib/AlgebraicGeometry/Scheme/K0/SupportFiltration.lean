/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0
public import ReasLib.AlgebraicGeometry.Scheme.Module.FilteredK0
public import ReasLib.CategoryTheory.Abelian.GrothendieckGroup
public import ReasLib.CategoryTheory.Abelian.GrothendieckGroup.Property

/-!
# The support-dimension filtration on coherent Grothendieck groups

This module collects the coherent Grothendieck group and the framework for
filtering coherent sheaves by the dimension of their support. It re-exports
the Serre quotient setup for an interval of the filtration, where sheaves
satisfying the lower dimension bound are killed inside the category for the
upper bound.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum TensorProduct Topology

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0'

variable {S X : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType f] (δ : S → ℤ) [IsDimensionFunction δ]

end AlgebraicGeometry.Scheme.K0'

