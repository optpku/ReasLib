/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowMotive.Duality
public import ReasLib.AlgebraicGeometry.ChowMotive.Additive
public import ReasLib.AlgebraicGeometry.Correspondence.Graph
public import ReasLib.AlgebraicGeometry.Correspondence.Chow
public import ReasLib.AlgebraicGeometry.ChowCohomology.FirstChern
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank

/-!
# Imports for projective bundles in Chow motives

This module brings together projective-bundle models, rank for finite locally
free scheme modules, and the first Chern class imports used for the
tautological line bundle. It also re-exports graph and Chow correspondence
imports and the inputs for duality and additive constructions on motives.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Correspondence
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace ChowMotive.ProjectiveBundle

variable {k : Type u} [Field k]

end ChowMotive.ProjectiveBundle
