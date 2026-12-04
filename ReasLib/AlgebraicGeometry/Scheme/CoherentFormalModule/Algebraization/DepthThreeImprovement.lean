/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Inequalities
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.MapAnnihilation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension
public import ReasLib.CategoryTheory.Pro.Presentation

/-!
# Depth, annihilation, and pro-objects in formal algebraization

This module re-exports local completion and depth infrastructure alongside
annihilation conditions on kernels and cokernels of maps of coherent formal
modules. It also collects scheme module cohomology, bounds on local cohomology,
dualizing complexes, and the presentation of pro-objects by cofiltered diagrams.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

namespace IsDepthThreeImprovement

variable {S : AffineAlgebraizationSetup A}
  {F : CoherentFormalModules S.U.toScheme
    ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)}
  {G G' : SequentialInverseSystem (RingedSpace.Coh ((S.U.toScheme).toRingedSpace))}
  {α : F.obj ⟶ G}

end IsDepthThreeImprovement

end AlgebraicGeometry.Scheme.CoherentFormalModules
