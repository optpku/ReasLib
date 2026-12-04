/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization.PrincipalFiniteLocalCohomology
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.Depth.Localization
public import Mathlib.Algebra.Regular.Defs

/-!
# Depth and local cohomology for principal algebraization

This module gathers imports for the principal-ideal setting of formal algebraization.
It brings together finiteness of local cohomology, dualizing complexes, completion
at the maximal ideal of a local ring, localization of depth, and regular elements.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

end AlgebraicGeometry.Scheme.CoherentFormalModules
