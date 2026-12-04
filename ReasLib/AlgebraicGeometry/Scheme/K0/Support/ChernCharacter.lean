/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Support.Ring
public import ReasLib.CategoryTheory.Pretriangulated.K0.Universal
public import ReasLib.AlgebraicGeometry.LocalizedChern.Classes
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Canonical
public import ReasLib.AlgebraicGeometry.BivariantClass.Nonnegative.Intersection

/-!
# Imports for the Chern character with support

This module collects the Grothendieck group with support, the universal property
for invariants additive on distinguished triangles, and the localized and
operational Chern class interfaces. It also re-exports intersection operations
for bivariant classes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open AlgebraicGeometry.LocalizedChern
open AlgebraicGeometry.BivariantClass.Nonnegative

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0WithSupport

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
variable {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
variable (i : Z ⟶ X.left) [IsClosedImmersion i]

end AlgebraicGeometry.Scheme.K0WithSupport
