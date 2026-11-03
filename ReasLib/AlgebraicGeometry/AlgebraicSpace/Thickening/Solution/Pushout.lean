/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SquareZeroExtension.Pushout
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SquareZeroExtension.Derived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.Solution

/-!
# Pushout of thickening solutions along a coefficient map

Coefficient pushout sends a square-zero algebra extension with prescribed coefficient
`c` to an extension with coefficient the postcomposition of `c` along `φ : ℱ ⟶ 𝒢`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open AlgebraicGeometry.AlgebraicSpace.Hom.SquareZeroAlgebraExtension
open AlgebraicGeometry.AlgebraicSpace.Hom.ThickeningSolution
open AlgebraicGeometry.AlgebraicSpace.Modules
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.ThickeningSolution

variable {S : Scheme.{u}} {X B B' : AlgebraicSpace S}
variable (i : B ⟶ B')  (f : X ⟶ B)

end AlgebraicGeometry.AlgebraicSpace.Hom.ThickeningSolution
