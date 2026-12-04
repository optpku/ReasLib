/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.EnvelopeClasses
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Triangulated.Connecting
public import ReasLib.AlgebraicGeometry.BivariantClass.Cutoff.MixedProduct

/-!
# Mixed localized Chern series and distinguished triangles

This module brings together the envelope-descent setting for mixed localized
Chern series and the derived Chern class interface for distinguished triangles
and their connecting morphisms. It also re-exports the bivariant cutoff
interface for products with ambient and relative terms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

open BivariantClass.Cutoff ChernClass.Derived
open ChowCohomology.Nonnegative.Completion
open RingedSpace.ModuleDerived.Morphism

variable {S : Scheme.{u}} [UniversallyCatenary S]
variable {δ : S → ℤ} [IsDimensionFunction δ]
variable {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
variable (i : Z ⟶ X.left) [IsClosedImmersion i]
variable (T : Triangle (RingedSpace.ModuleDerived X.left.toRingedSpace))
variable (hT : T ∈ distTriang (RingedSpace.ModuleDerived X.left.toRingedSpace))

variable (p1 p3 : ℕ)

end AlgebraicGeometry.LocalizedChern
