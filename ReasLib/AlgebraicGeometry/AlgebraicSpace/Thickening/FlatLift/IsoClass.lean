/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Torsor.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift.Translation


/-!
# Isomorphism classes of flat first-order lifts

This module reexports the additive torsor interface and the imports used for
translation of flat lifts across first-order thickenings of algebraic spaces.
Those imports bring together square-zero algebras, Ext groups for flat lifts,
and presented solutions of the first-order deformation equation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open AlgebraicGeometry.AlgebraicSpace.SquareZeroExtension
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
