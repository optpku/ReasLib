/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Inequalities
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension

/-!
# Coherent completion and cohomological dimension

This module re-exports local completion and depth infrastructure together
with the local cohomological dimension of a finitely generated ideal, expressed
as the least admissible upper bound on the degrees of local cohomology.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end AlgebraicGeometry.Scheme.CoherentFormalModules
