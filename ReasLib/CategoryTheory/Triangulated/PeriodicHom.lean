/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.Rotate
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Mathlib.CategoryTheory.Triangulated.TriangleShift
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Matress

/-!
# Periodic Hom terms for triangles

The three objects of a triangle extend to an integer-indexed family by applying
one shift for every three degrees. Two triangles give a bigraded family of additive
Hom groups, with the source in degree `-p` and the target in degree `q`.

The file defines precomposition and postcomposition as additive group morphisms,
along with the forward and inverse actions of the shift on morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated ComplexShape HomologicalComplex₂ Limits

universe v u

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace Matress

/-- The object in degree `p = 3n+i` is the `i`th triangle object shifted by `n`. -/
def triangleObject (T : Triangle D) (p : ℤ) : D :=
  (if p % 3 = 0 then T.obj₁ else if p % 3 = 1 then T.obj₂ else T.obj₃)⟦p / 3⟧

-- Local declaration justification (metaprogramming implementation): Export the private equality proof for use in exposed object transports.

-- Local declaration justification (metaprogramming implementation): Export the private period equality proof for use in exposed object transports.

-- Local declaration justification (metaprogramming implementation): The exposed transition uses the private successor equality only as a cast proof.

-- Local declaration justification (metaprogramming implementation): The exposed period comparison uses the private index equality only as a cast proof.

/-- The additive Hom-group term `K^{p,q} = Hom (X^{-p}, Y^q)` of two triangles. -/
def term (X Y : Triangle D) (p q : ℤ) : AddCommGrpCat :=
  AddCommGrpCat.of (triangleObject X (-p) ⟶ triangleObject Y q)

/-- Precomposition by a morphism in `D`, viewed as an additive-group morphism. -/
def precomposeHom {A B C : D} (f : A ⟶ B) :
    AddCommGrpCat.of (B ⟶ C) ⟶ AddCommGrpCat.of (A ⟶ C) :=
  AddCommGrpCat.ofHom
    { toFun := fun g => f ≫ g
      map_zero' := comp_zero
      map_add' := fun g h => Preadditive.comp_add _ _ _ _ g h }

/-- Postcomposition by a morphism in `D`, viewed as an additive-group morphism. -/
def postcomposeHom {A B C : D} (f : B ⟶ C) :
    AddCommGrpCat.of (A ⟶ B) ⟶ AddCommGrpCat.of (A ⟶ C) :=
  AddCommGrpCat.ofHom
    { toFun := fun g => g ≫ f
      map_zero' := zero_comp
      map_add' := fun g h => Preadditive.add_comp _ _ _ g h _ }

/-- The forward action of the shift on a morphism. -/
def shiftHom {A B : D} (f : A ⟶ B) :
    A⟦(1 : ℤ)⟧ ⟶ B⟦(1 : ℤ)⟧ :=
  (shiftFunctor D 1).map f

/-- The inverse action of the shift on a shifted morphism. -/
def unshiftHom {A B : D} (f : A⟦(1 : ℤ)⟧ ⟶ B⟦(1 : ℤ)⟧) : A ⟶ B :=
  (shiftShiftNeg A (1 : ℤ)).inv ≫ (shiftFunctor D (-1)).map f ≫
    (shiftShiftNeg B (1 : ℤ)).hom

end Matress

end HomologicalComplex₂

end
