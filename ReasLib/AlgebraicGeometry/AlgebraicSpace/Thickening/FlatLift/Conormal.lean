/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.ClosedMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Difference

/-!
# Conormal modules and flat lifts of algebraic spaces

This module reexports the setup for flat lifts across first-order thickenings,
global sections of modules, and conormal modules of closed immersions. It also
reexports the treatment of differences of lifted structure maps in terms of
relative derivations and the first-order conormal inclusion.
-/

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift
variable {S : Scheme.{u}} {Y Y' X : AlgebraicSpace S}
variable {t : Y ⟶ Y'}  {f : X ⟶ Y} [Flat f]

end AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
noncomputable section
namespace AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift.CanonicalKernel
variable {S : Scheme.{u}} {Y Y' X : AlgebraicSpace S}
variable {t : Y ⟶ Y'}  {f : X ⟶ Y} [Flat f]

end AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift.CanonicalKernel
