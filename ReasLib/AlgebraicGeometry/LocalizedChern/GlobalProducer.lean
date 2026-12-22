/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.GlobalRankLocus
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.CellSheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Eta
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover.Constructed
public import ReasLib.AlgebraicGeometry.LocalizedChern.DerivedEnvelopeCaps
public import ReasLib.AlgebraicGeometry.LocalizedChern.Situation
public import ReasLib.AlgebraicGeometry.BivariantClass.GysinAtInfinity

/-!
# Graph deformation and the localized infinity class

The graph deformation of a perfect derived module carries a characteristic
class on the inverse image of the closed center. Envelope descent constructs
this characteristic class, and descent along the closed cover of the infinity
fiber gives its localized infinity class.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.PerfectGraphAtlas
noncomputable section
universe u

namespace AlgebraicGeometry.LocalizedChern.GlobalProducer

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
  (X : Over S) [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
  (i : Z ⟶ X.left) [IsClosedImmersion i]
  
  (E : RingedSpace.ModuleDerived X.left.toRingedSpace) (q : ℕ)
  (mode : RestrictionBehavior) 

/-- The projection from the relative projective-line family to its base scheme. -/
abbrev projection : ProjectiveLineFamily.space X ⟶ X.left :=
  pullback.fst X.hom (ProjectiveSpace.toBase 1 S)

/-- The infinity divisor of the relative projective-line family. -/
abbrev divisor := BivariantClass.GysinAtInfinity.ambientInfinityDivisor X

end AlgebraicGeometry.LocalizedChern.GlobalProducer
