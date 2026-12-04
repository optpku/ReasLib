/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift.Conormal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.SquareZeroRealization
public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.Solution

/-!
# Square-zero algebras for flat lifts of algebraic spaces

This module reexports the conormal setup for flat lifts and the ringed-site
formulation of the first-order deformation equation. It also reexports the
realization of locally surjective square-zero extensions of the small étale
structure sheaf with quasi-coherent kernel by first-order thickenings.
-/

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.SquareZeroExtension
open SheafOfModules.RingedSite
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift
variable {S : Scheme.{u}} {Y Y' X : AlgebraicSpace S}
variable {t : Y ⟶ Y'}  {f : X ⟶ Y} [Flat f]

end AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
open AlgebraicGeometry.AlgebraicSpace.SquareZeroExtension
open SheafOfModules.RingedSite
noncomputable section
namespace AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift.SmallKernel
variable {S : Scheme.{u}} {Y Y' X : AlgebraicSpace S}
variable {t : Y ⟶ Y'}  {f : X ⟶ Y} [Flat f]

end AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift.SmallKernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.SquareZeroExtension
open SheafOfModules.RingedSite
noncomputable section
namespace AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift
variable {S : Scheme.{u}} {Y Y' X : AlgebraicSpace S}
variable {t : Y ⟶ Y'}  {f : X ⟶ Y} [Flat f]

end AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift
