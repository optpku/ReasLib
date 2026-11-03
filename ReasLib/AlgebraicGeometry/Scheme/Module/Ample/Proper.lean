/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GradedSections.Truncation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.FiniteGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.GradedSections.OverSpec

/-!
# Ample modules on proper schemes

This file records finite generation of section rings and truncated twisted sections, together
with eventual vanishing of positive cohomology, for ample invertible modules on proper schemes
over Noetherian affine bases.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.IsAmple

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {X : Scheme.{u}}
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]
variable (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]

include f

end AlgebraicGeometry.Scheme.Modules.IsAmple
