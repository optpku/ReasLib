/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.PolynomialTower
public import ReasLib.AlgebraicGeometry.RingedSite.PolynomialAugmentation
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import ReasLib.CategoryTheory.Sites.Chaotic

/-!
# Ringed topoi of polynomial squares

The three opposite polynomial-tower functors restrict the corresponding
structure sheaves and induce morphisms of ringed topoi.
-/

@[expose] public section

open CategoryTheory Opposite
open CommAlgCat.Over.Polynomial

noncomputable section

universe u

namespace RingedSite.Cotangent.PolynomialTower

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

/-- The opposite category of polynomial squares over `A → B → C`. -/
abbrev site := (Algebra.PolynomialTower A B C)ᵒᵖ

/-- The first opposite projection sends a polynomial square to its first augmented algebra. -/
def u1 : site A B C ⥤ Algebra.PolynomialSite A B :=
  (Algebra.PolynomialTower.forgetToBase A B C).op

/-- The second opposite projection views the second augmented algebra over `A`. -/
def u2 : site A B C ⥤ Algebra.PolynomialSite A C :=
  (Algebra.PolynomialTower.forgetToOverA A B C).op

/-- The third opposite projection tensors the second algebra with `B` over the first. -/
def u3 : site A B C ⥤ Algebra.PolynomialSite B C :=
  (Algebra.PolynomialTower.forgetToOverB A B C).op

/-- The first opposite projection evaluates to the opposite first augmented algebra. -/
theorem u1_obj (X : Algebra.PolynomialTower A B C) :
    (u1 A B C).obj (op X) = op (Algebra.PolynomialTower.base X) := rfl

/-- The second opposite projection evaluates to the opposite second augmented algebra. -/
theorem u2_obj (X : Algebra.PolynomialTower A B C) :
    (u2 A B C).obj (op X) = op (Algebra.PolynomialTower.overA X) := rfl

/-- The third opposite projection evaluates to the opposite tensor augmentation. -/
theorem u3_obj (X : Algebra.PolynomialTower A B C) :
    (u3 A B C).obj (op X) = op (Algebra.PolynomialTower.tensorOverBase X) := rfl

/-- The first opposite projection acts by the opposite first component on morphisms. -/
theorem u1_map {X Y : Algebra.PolynomialTower A B C} (f : X ⟶ Y) :
    (u1 A B C).map f.op = ((Algebra.PolynomialTower.forgetToBase A B C).map f).op := rfl

/-- The second opposite projection acts by the opposite second component on morphisms. -/
theorem u2_map {X Y : Algebra.PolynomialTower A B C} (f : X ⟶ Y) :
    (u2 A B C).map f.op = ((Algebra.PolynomialTower.forgetToOverA A B C).map f).op := rfl

/-- The third opposite projection acts by the opposite tensor map on morphisms. -/
theorem u3_map {X Y : Algebra.PolynomialTower A B C} (f : X ⟶ Y) :
    (u3 A B C).map f.op = ((Algebra.PolynomialTower.forgetToOverB A B C).map f).op := rfl

end RingedSite.Cotangent.PolynomialTower
