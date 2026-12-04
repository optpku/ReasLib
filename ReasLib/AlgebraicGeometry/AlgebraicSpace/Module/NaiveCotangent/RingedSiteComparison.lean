/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.NaiveCotangent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.SquareZeroRealization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent

/-!
# Naive cotangent complexes on algebraic spaces and ringed sites

This module re-exports the naive cotangent complex of a morphism of algebraic spaces,
obtained by sheafifying the objectwise two-term complex of the inverse-image structure map
on the small étale site. It also re-exports the ringed-site construction from canonical
polynomial presentations and the realization of locally surjective square-zero extensions
with quasi-coherent kernel as first-order thickenings.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open CategoryTheory.Sheaf
open SheafOfModules.RingedSite
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.Hom.GeometricNL
variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

end AlgebraicGeometry.AlgebraicSpace.Hom.GeometricNL

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom CategoryTheory.Sheaf
open SheafOfModules.RingedSite Algebra Algebra.Extension
noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Hom.GeometricNL
variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

end AlgebraicGeometry.AlgebraicSpace.Hom.GeometricNL
