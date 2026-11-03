/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.ChaoticClosure
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.ChaoticCohomology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.CommRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.AffineEtale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.UniverseLift

/-!
# Affine étale and chaotic presentations of derived quasi-coherence

The affine étale ringed site, the same affine site with the chaotic topology,
and the comparison-map category `QC` give presentations of derived modules with
quasi-coherent cohomology.

The enlarged ambient categories use module universe `u + 1` and coefficient
rings in `CommRingCat.{u + 1}`. Each presentation requires every cohomology
module sheaf to have `u`-small sections on every object of its site. Thus all
presentations have the same effective module universe `u` as the native category
`DerivedQCoh X`; the lifted small étale presentation permits comparison between them.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open SheafOfModules.RingedSite
open RingedSite.Hom
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
