/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension.Pushout
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Hom

/-!
# Pushouts along commuting triangles of first-order thickenings

Compatibility of infinitesimal maps and pushout constructions transport along the
triangle identity of a morphism of first-order thickenings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.IsFirstOrderThickening hiding Hom
open AlgebraicGeometry.RingedSpace.Modules
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Modules
namespace InfinitesimalExtension

variable {X : RingedSpace.{u}}

variable {X1 X2 : RingedSpace.{u}}
variable {i1 : X ⟶ X1} {i2 : X ⟶ X2}
variable [IsFirstOrderThickening i1] [IsFirstOrderThickening i2]

end InfinitesimalExtension
end AlgebraicGeometry.RingedSpace.Modules
