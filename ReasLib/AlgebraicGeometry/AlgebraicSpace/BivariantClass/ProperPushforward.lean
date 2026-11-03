/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.BivariantClass
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback.Good
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper.BaseChange

/-! # Proper pushforward of algebraic-space bivariant classes -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.BivariantClass

variable {S : Scheme.{u}} {B X Y Z : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (δ : Points B → ℤ) 
variable (pZ : Z ⟶ B) [QuasiSeparated pZ] [LocallyOfFiniteType pZ]
variable (f : X ⟶ Y) (g : Y ⟶ Z)
variable [QuasiSeparated (g ≫ pZ)] [LocallyOfFiniteType (g ≫ pZ)]
variable [QuasiSeparated ((f ≫ g) ≫ pZ)] [LocallyOfFiniteType ((f ≫ g) ≫ pZ)]

end AlgebraicGeometry.AlgebraicSpace.BivariantClass
