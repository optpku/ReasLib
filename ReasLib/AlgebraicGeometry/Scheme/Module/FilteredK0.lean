/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent.SupportDimension.Inclusion
public import ReasLib.AlgebraicGeometry.Scheme.Module.GradedK0.Equivalence

/-!
# Grothendieck groups of intervals in the coherent support filtration

This file defines the Serre quotient of coherent sheaves supported in dimension at most an
upper bound by those supported in dimension at most a lower bound. It also constructs the
canonical maps from cycles and from the associated graded Grothendieck group.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Inside coherent sheaves supported in dimension at most `upper`, the objects supported in
dimension at most `lower`. -/
def filteredLowerCoh {X : Scheme.{u}} (d : X → ℤ) (upper lower : ℤ) :
    ObjectProperty (RingedSpace.CohLE X.toRingedSpace d upper) :=
  (RingedSpace.Coh.supportDimensionLE d lower).inverseImage
    (RingedSpace.Coh.supportDimensionLE d upper).ι

namespace FilteredCoh

variable {S X : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType f] (δ : S → ℤ) [IsDimensionFunction δ] (upper lower : ℤ)

end FilteredCoh

namespace FilteredK0

variable {S X : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType f] (δ : S → ℤ) [IsDimensionFunction δ] (upper lower : ℤ)

end FilteredK0

namespace CycleGroup

variable {S X : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType f] (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)

end CycleGroup

namespace GradedK0

variable {S X : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType f] (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)

end GradedK0

end AlgebraicGeometry.Scheme.Modules
