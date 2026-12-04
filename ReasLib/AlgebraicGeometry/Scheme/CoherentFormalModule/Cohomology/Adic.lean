/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Cohomology.InverseSystem
public import ReasLib.Algebra.Category.ModuleCat.Topology.Limit
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension

/-!
# Adic topologies for formal module cohomology

This module gathers the ingredients for studying cohomology of coherent formal
modules with a topology on the inverse limit. It re-exports the limit topology
from discrete module stages, adic topologies from powers of an ideal, ideal
sheaves on affine spectra, and bounds on local cohomology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end AlgebraicGeometry.Scheme.CoherentFormalModules
