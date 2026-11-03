/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.UniverseLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentComplex.SiteTransport
public import ReasLib.AlgebraicGeometry.Scheme.Module.CotangentComplex
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RestrictToScheme.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.SiteComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.CotangentInverseImage
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.Functoriality
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfSite
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ModuleAdjunction

/-! # Scheme comparison for algebraic-space cotangent complexes -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex ComplexShape TopologicalSpace
open SheafOfModules.RingedSite

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Cotangent

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Cotangent
