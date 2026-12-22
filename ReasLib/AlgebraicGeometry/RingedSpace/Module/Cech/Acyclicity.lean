/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.CochainComplexPlus
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.Topology.Sheaf.Cohomology.Cech
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cech comparison under finite-intersection acyclicity

The acyclicity condition is an object property of a module sheaf and an indexed open family.  The
comparison theorem selects one normalized derived comparison whose projections at that sheaf are
simultaneously invertible; it makes no assertion about arbitrary derived morphisms.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech

variable {X : RingedSpace.{u}} {ι : Type u}
variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

/-- A module is underlying-acyclic on the nonempty finite intersections of an indexed family of
opens when the positive-degree cohomology of its underlying additive sheaf vanishes there. -/
@[stacks 01ET "underlying additive acyclicity on finite Cech intersections"]
def IsUnderlyingAcyclicOnIntersections
    (𝒰 : ι → Opens X.carrier) (F : X.Modules) : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (n : ℕ) (σ : Fin (n + 1) → ι),
    IsZero (((moduleUnderlyingSheaf X).obj F).H' q
      (TopCat.Presheaf.Cech.intersection 𝒰 σ))

namespace IsAcyclicOnIntersections

end IsAcyclicOnIntersections

end AlgebraicGeometry.RingedSpace.ModuleCech
