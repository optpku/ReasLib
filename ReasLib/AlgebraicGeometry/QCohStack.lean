/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback

/-!
# The category of pairs of an `S`-scheme and a quasi-coherent sheaf

Objects of `QCohStack` are pairs `(X, F)` with `X` an `S`-scheme and `F` quasi-coherent on `X`.
A morphism `(Y, G) ⟶ (X, F)` is a morphism `f : Y ⟶ X` over `S` together with a map
`(QCoh.pullback f).obj F ⟶ G` in `QCoh Y`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.QCohStack

/-- An object of `QCohStack` over `S` is an `S`-scheme together with a quasi-coherent sheaf. -/
def Obj (S : Scheme.{u}) := Σ base : Over S, Scheme.QCoh base.left

/-- The underlying object of `(Sch/S)` associated to an object of `QCohStack`. -/
def Obj.base {S : Scheme.{u}} (x : Obj S) : Over S := x.1

/-- The quasi-coherent sheaf associated to an object of `QCohStack`. -/
def Obj.sheaf {S : Scheme.{u}} (x : Obj S) : Scheme.QCoh x.base.left := x.2

/-- Package an `S`-scheme and a quasi-coherent sheaf as an object of `QCohStack`. -/
def of {S : Scheme.{u}} (X : Over S) (F : Scheme.QCoh X.left) : Obj S :=
  ⟨X, F⟩

end AlgebraicGeometry.QCohStack
