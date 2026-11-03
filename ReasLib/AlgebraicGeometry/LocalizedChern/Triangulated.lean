/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.Classes
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Representative.Morphism

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

open RingedSpace.ModuleDerived.Morphism

variable {S : Scheme.{u}} [UniversallyCatenary S]
variable {δ : S → ℤ} [IsDimensionFunction δ]
variable {X : Over S} [LocallyOfFiniteType X.hom]
variable {Z : Scheme.{u}}
variable (i : Z ⟶ X.left) [IsClosedImmersion i]
variable (T : Triangle (RingedSpace.ModuleDerived X.left.toRingedSpace))
variable (hT : T ∈ distTriang (RingedSpace.ModuleDerived X.left.toRingedSpace))

end AlgebraicGeometry.LocalizedChern
