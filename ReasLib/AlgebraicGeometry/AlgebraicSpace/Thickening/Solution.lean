/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SquareZeroExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.CommRingInverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FirstOrder

/-!
# Solutions for a first-order thickening of algebraic spaces

A solution of the displayed first-order deformation equation for a morphism
`f : X ⟶ B` and a first-order thickening `i : B ⟶ B'` is an identity-base
square-zero `f⁻¹𝒪_{B'}`-algebra extension of `𝒪_X` whose induced map on
kernels equals the given coefficient `c : f⁻¹J ⟶ ℱ` of `f⁻¹𝒪_B`-modules.
-/

@[expose] public section

-- The transparent coefficient construction uses a private scalar-compatibility proof.
set_option backward.privateInPublic true

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.ObjectProperty CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.SquareZeroExtension
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.ThickeningSolution

variable {S : Scheme.{u}} {X B B' : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Hom.ThickeningSolution
