/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Maps on dual Hom spaces

In a linear category over a field, postcomposition and precomposition induce
linear maps on Hom spaces. Dualizing these maps gives
`SerreFunctor.homDualRightMap`, which varies the target of the Hom space
contravariantly, and `SerreFunctor.homDualLeftMap`, which varies the source
covariantly.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.SerreFunctor

variable {T : Type u} [Category.{v} T] [Preadditive T]

/-- Dualization of postcomposition, giving the map of `homDualRight`. -/
def homDualRightMap (k : Type w) [Field k] [Linear k T] (X : T)
    {Y Z : Tᵒᵖ} (f : Y ⟶ Z) :
    Module.Dual k (X ⟶ Y.unop) ⟶ Module.Dual k (X ⟶ Z.unop) :=
  ↾fun φ ↦ (CategoryTheory.Linear.rightComp k X f.unop).dualMap φ

/-- Dualization of precomposition, giving the map of `homDualLeft`. -/
def homDualLeftMap (k : Type w) [Field k] [Linear k T] (X : T)
    {Y Z : T} (f : Y ⟶ Z) :
    Module.Dual k (Y ⟶ X) ⟶ Module.Dual k (Z ⟶ X) :=
  ↾fun φ ↦ (CategoryTheory.Linear.leftComp k X f).dualMap φ

end CategoryTheory.SerreFunctor

end
