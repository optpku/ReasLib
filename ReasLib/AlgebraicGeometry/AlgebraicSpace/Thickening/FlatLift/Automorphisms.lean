/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift.Conormal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.NaiveCotangent.ExtZero
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.Hom

/-!
# Tools for studying automorphisms of flat lifts

This module collects the conormal and degree-zero derived Ext interfaces used
to study flat lifts of algebraic spaces. It also re-exports the structure
sheaf description of morphisms between thickenings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open AlgebraicGeometry.AlgebraicSpace.Thickening
open scoped AlgebraicGeometry.AlgebraicSpace DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Thickening
namespace FlatLift

variable {S : Scheme.{u}} {Y Y' X : AlgebraicSpace S}
variable {t : Y ⟶ Y'}  {f : X ⟶ Y} [Flat f]

end FlatLift
end AlgebraicGeometry.AlgebraicSpace.Thickening
