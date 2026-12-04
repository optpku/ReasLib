/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Pushforward
public import ReasLib.AlgebraicGeometry.CycleGroup
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Lattice

/-!
# Cycle groups and closed covers

This module re-exports fixed-dimensional cycle groups and pushforward along
quasicompact morphisms, together with the ideal-sheaf descriptions of
scheme-theoretic unions and intersections. It also imports short complexes of
abelian groups for the study of cycles on closed covers.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.CycleGroup.ClosedCover

variable {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]

end AlgebraicGeometry.CycleGroup.ClosedCover
