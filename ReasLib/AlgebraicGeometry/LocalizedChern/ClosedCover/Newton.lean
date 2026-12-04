/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Newton
public import ReasLib.AlgebraicGeometry.BivariantClass.Cutoff.Basic
public import ReasLib.AlgebraicGeometry.BivariantClass.FiniteSum
public import ReasLib.AlgebraicGeometry.BivariantClass.Intersection

/-!
# Newton polynomials for localized Chern classes on closed covers

This module re-exports the Newton polynomial interface for derived Chern classes
and the Chow-theoretic setting of a cover by two closed subschemes. It also gathers
bivariant intersection, finite sums, and the homogeneous cutoff interface, which
uses ambient classes below the cutoff and relative classes at and above it.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

section

variable {S : Scheme.{u}} [UniversallyCatenary S]
variable {δ : S → ℤ} [IsDimensionFunction δ]
variable {X : Over S} [LocallyOfFiniteType X.hom]
variable {X₁ X₂ : Scheme.{u}}
variable (i₁ : X₁ ⟶ X.left) (i₂ : X₂ ⟶ X.left)
variable [IsClosedImmersion i₁] [IsClosedImmersion i₂]
variable (cover : Set.range i₁.base ∪ Set.range i₂.base = Set.univ)
variable (E₂ : RingedSpace.ModuleDerived X₂.toRingedSpace)

end

end AlgebraicGeometry.LocalizedChern
