/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatLift
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Lift.Relative
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-!
# Automorphisms of flat lifts

Relative ideal-valued perturbations of the identity identify Ext⁰ with the
automorphisms of a flat lift inducing the identity on its specified reduction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian (Ext)
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Hom.ModuleMap (Lift)
open AlgebraicGeometry.RingedSpace.Modules
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening.Hom.FlatLift

variable {T U : Thickening.{u}} [IsFirstOrderThickening T.hom]
  [IsFirstOrderThickening U.hom] {g : T ⟶ U} {F : T.left.Modules}

end AlgebraicGeometry.RingedSpace.Thickening.Hom.FlatLift
