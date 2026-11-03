/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension.Ext
public import ReasLib.AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension.Pushout

/-!
# Pushouts and Ext¹ classes of infinitesimal extensions

For compatible trivializations of first-order thickenings, the canonical pushout on
isomorphism classes of infinitesimal extensions commutes with restriction to Ext¹ classes
and postcomposition along the kernel comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian (Ext)
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.IsFirstOrderThickening
open AlgebraicGeometry.RingedSpace.Modules
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Modules
namespace InfinitesimalExtension

variable {X X1 X2 : RingedSpace.{u}} {i1 : X ⟶ X1}
variable [IsFirstOrderThickening i1]
variable {h : X1 ⟶ X2} [IsFirstOrderThickening (i1 ≫ h)]

variable (τ1 : Trivialization i1) (τ2 : Trivialization (i1 ≫ h))

end InfinitesimalExtension
end AlgebraicGeometry.RingedSpace.Modules
