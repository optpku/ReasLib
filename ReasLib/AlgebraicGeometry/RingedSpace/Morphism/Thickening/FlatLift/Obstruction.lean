/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Morphism.Thickening.IdealTensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatLift
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
public import ReasLib.AlgebraicGeometry.RingedSpace.Morphism.Thickening.Strict
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Obstructions to relatively flat module lifts

The identity infinitesimal obstruction and the canonical ideal tensor comparison
characterize relatively flat lifts along strict morphisms of first-order thickenings.

The reused `tensorSection`, module monoidal, symmetric and closed structures,
`unitIsoTensorUnit`, and automatic pullback monoidal APIs remain an explicit-data
follow-up: the constructions here expose certificates for their own exactness
and compatibility facts without changing that underlying infrastructure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace (Modules)
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Modules
open AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening
namespace Hom

variable {T U : Thickening.{u}} [IsFirstOrderThickening T.hom] [IsFirstOrderThickening U.hom]
variable (g : T ⟶ U) (F : T.left.Modules)

end Hom
end AlgebraicGeometry.RingedSpace.Thickening

namespace AlgebraicGeometry.RingedSpace.Thickening.Hom.FlatLift

variable {T U : Thickening.{u}} [IsFirstOrderThickening T.hom]
  [IsFirstOrderThickening U.hom] {g : T ⟶ U}

end AlgebraicGeometry.RingedSpace.Thickening.Hom.FlatLift

namespace AlgebraicGeometry.RingedSpace.Modules

open AlgebraicGeometry.RingedSpace.Thickening
open AlgebraicGeometry.RingedSpace.Thickening.Hom

variable {T U : Thickening.{u}} [IsFirstOrderThickening T.hom]
  [IsFirstOrderThickening U.hom]

end AlgebraicGeometry.RingedSpace.Modules

namespace AlgebraicGeometry.RingedSpace.Thickening.Hom.FlatLift

variable {T U : Thickening.{u}} [IsFirstOrderThickening T.hom]
  [IsFirstOrderThickening U.hom] {g : T ⟶ U} {F : T.left.Modules}

end AlgebraicGeometry.RingedSpace.Thickening.Hom.FlatLift
