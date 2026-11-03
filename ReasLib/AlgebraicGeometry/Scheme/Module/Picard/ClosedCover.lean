/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.Order
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NonvanishingLocus
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic

/-!
# Invertible modules on finite closed covers

This leaf owns the nonvanishing and section-compatibility data needed to glue
invertible scheme modules from a finite closed cover with discrete pairwise
intersections.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory
open RingedSpace RingedSpace.Hom SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.ClosedCover

end AlgebraicGeometry.Scheme.Modules.ClosedCover
