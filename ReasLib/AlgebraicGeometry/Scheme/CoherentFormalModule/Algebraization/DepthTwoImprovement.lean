/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.WithBotTop
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization.DepthOneImprovement
public import ReasLib.AlgebraicGeometry.Scheme.Module.Depth.ImprovementAlong

/-!
# Depth-two tools for formal algebraization

This module collects imports for improving the depth of coherent modules along a
locus. It brings together the depth-one tools for coherent formal modules and the
cohomological dimension of local cohomology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

end AlgebraicGeometry.Scheme.CoherentFormalModules
