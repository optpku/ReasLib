/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomological acyclicity on families of opens

This leaf records positive-degree vanishing on a chosen family of opens.  The primary owner keeps
the natural module structure over each section ring; the underlying additive-sheaf formulation is
available through a named comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCohomology

variable {X : RingedSpace.{u}}

namespace IsAcyclicOn

end IsAcyclicOn

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

/-- The underlying additive-sheaf form of cohomological acyclicity on `B`. -/
@[stacks 08C2 "underlying sheaf cohomology acyclicity on a family of opens"]
def IsUnderlyingAcyclicOn (F : X.Modules) (B : Set (Opens X.carrier)) : Prop :=
  ∀ ⦃U : Opens X.carrier⦄, U ∈ B → ∀ p : ℕ, 0 < p →
    IsZero (((moduleUnderlyingSheaf X).obj F).H' p U)

end AlgebraicGeometry.RingedSpace.ModuleCohomology
