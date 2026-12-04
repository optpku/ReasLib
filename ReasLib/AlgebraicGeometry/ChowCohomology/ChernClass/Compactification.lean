/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Compactification
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Proper
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.BivariantClass.Cospan.PushPull
public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.Formula
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass
public import ReasLib.AlgebraicGeometry.ChowCohomology.Completion.Integral
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Properties
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Koszul
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Imports for projective compactification and Chern classes

This module re-exports material on vector bundles associated to finite
locally free modules and their projective compactifications. It brings
together pushforward and pullback for bivariant cospans, the Chow group
projective-bundle formula, and the integral completion of nonnegative
Chow cohomology. It also re-exports exterior powers, Koszul complexes,
and derived categories of modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Scheme.ProjectiveBundle.Compactification
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowCohomology.ChernClass.Compactification

section Koszul

variable {X E : Scheme.{u}} (C : X.Modules) (π : E ⟶ X)

end Koszul

variable {S X E : Scheme.{u}} [UniversallyCatenary S]
variable (δ : S → ℤ) [IsDimensionFunction δ]
variable (p : X ⟶ S) [LocallyOfFiniteType p]
variable (C : X.Modules) (r : ℕ) [hC : C.IsFiniteLocallyFreeOfRank r]
variable (π : E ⟶ X)

end AlgebraicGeometry.ChowCohomology.ChernClass.Compactification
