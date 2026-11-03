/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.CycleGroup.Point
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle.Additivity
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent.SupportDimension.Serre
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.CategoryTheory.Abelian.GrothendieckGroup.SerreQuotient

/-!
# Cycles and the dimension-graded Grothendieck group

This file defines the Serre quotient of coherent sheaves in two consecutive support
dimensions and the two concrete additive maps comparing its Grothendieck group with cycles.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Inside coherent sheaves supported in dimension at most `k`, the objects supported in
dimension at most `k - 1`. -/
def lowerCoh {X : Scheme.{u}} (d : X → ℤ) (k : ℤ) :
    ObjectProperty (RingedSpace.CohLE X.toRingedSpace d k) :=
  (RingedSpace.Coh.supportDimensionLE d (k - 1)).inverseImage
    (RingedSpace.Coh.supportDimensionLE d k).ι

namespace GradedK0

variable {S X : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType f] (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)

end GradedK0

end AlgebraicGeometry.Scheme.Modules
