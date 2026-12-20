/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site

/-!
# Pointwise finite-rank freeness

This module records when a module sheaf is free of a fixed finite rank on some open
neighbourhood of a specified point.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules

variable {X : RingedSpace.{u}}

/-- A module sheaf is free of rank `r` at `x` if it has a rank-`r` free trivialization on an
open neighbourhood of `x`. -/
def IsFreeOfRankAt (r : ℕ) (F : X.Modules) (x : X) : Prop :=
  ∃ (U : Opens X) (_ : x ∈ U), Nonempty (F.over U ≅ SheafOfModules.freeFin r)

namespace IsFreeOfRankAt

end IsFreeOfRankAt

namespace IsFiniteLocallyFreeOfRank

end IsFiniteLocallyFreeOfRank

end SheafOfModules
