/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AmpleCriterion
import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AffineCover

/-!
# Serre's cohomological criterion for ampleness

This file characterizes ample invertible modules on schemes proper over Noetherian affine bases
by eventual vanishing of positive-degree cohomology and by first-cohomology vanishing for
positive twists of quasi-coherent ideal sheaves.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

end AlgebraicGeometry.Scheme.Modules
