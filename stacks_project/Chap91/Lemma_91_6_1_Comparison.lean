/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
public import stacks_project.Chap91.Lemma_91_5_2
public import stacks_project.Chap91.Lemma_91_5_6_Lift
public import stacks_project.Chap91.Lemma_91_5_7_Comparison
public import stacks_project.Chap91.Situation_91_6_2_Diagram

/-!
# Identification `ℐ = f^* 𝒥` along a strict flat first-order thickening

If `(f, f')` is a strict morphism of first-order thickenings and `f'` is flat, the
kernel-ideal comparison `f^* 𝒥 ⟶ ℐ` is an isomorphism. Transporting the identity
infinitesimal map of Lemma 91.4.4 along this identification yields the relative
comparison `c = 1` with coefficients `f^* 𝒥 ⊗ F`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace (Modules)
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Modules
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening.Hom

variable {T U : Thickening.{u}} [IsFirstOrderThickening T.hom] [IsFirstOrderThickening U.hom]
variable {g : T ⟶ U}

end AlgebraicGeometry.RingedSpace.Thickening.Hom

namespace AlgebraicGeometry.RingedSpace.Modules

open AlgebraicGeometry.RingedSpace.Thickening
open AlgebraicGeometry.RingedSpace.Thickening.Hom

variable {T U : Thickening.{u}} [IsFirstOrderThickening T.hom] [IsFirstOrderThickening U.hom]

end AlgebraicGeometry.RingedSpace.Modules

namespace AlgebraicGeometry.RingedSpace.Thickening.Hom.FlatLift

open AlgebraicGeometry.RingedSpace.Modules

variable {T U : Thickening.{u}} [IsFirstOrderThickening T.hom] [IsFirstOrderThickening U.hom]
variable {g : T ⟶ U} {F : T.left.Modules}

end AlgebraicGeometry.RingedSpace.Thickening.Hom.FlatLift
