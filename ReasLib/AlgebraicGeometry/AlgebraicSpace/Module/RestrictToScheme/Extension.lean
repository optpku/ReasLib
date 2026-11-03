/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PullbackSmallSource
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Equivalence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.PresentationComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Composition
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace

/-! # Extension of modules from the Zariski site to the small étale site -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SchemeRestriction
variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SchemeRestriction

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
open DerivedQCoh.SchemeRestriction
variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SchemeRestriction
variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SchemeRestriction
