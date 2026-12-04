/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift.Algebra
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift.Ext
public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.Solution.Presented

/-!
# Translation of flat lifts across first-order thickenings

This module collects the algebra and Ext interfaces for flat lifts of
algebraic spaces. The public imports also bring in translation and
difference for ringed-site lifts with presentations, and the homology
sequence for distinguished triangles.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open CategoryTheory.ConcreteCategory
open Algebra Algebra.Extension Algebra.Generators MvPolynomial
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.SquareZeroExtension
open AlgebraicGeometry.AlgebraicSpace.Thickening
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry.AlgebraicSpace DerivedExt
open TrivSqZeroExt

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Thickening
namespace FlatLift

variable {S : Scheme.{u}} {Y Y' X : AlgebraicSpace S}
variable {t : Y ⟶ Y'}  {f : X ⟶ Y} [Flat f]

end FlatLift
end AlgebraicGeometry.AlgebraicSpace.Thickening
