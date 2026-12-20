/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Underlying
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.FinitePresentation
public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Finite quasi-coherent algebra sheaves

This file defines finiteness of a quasi-coherent algebra sheaf through its underlying module and
states its approximation by finite, finitely presentable quasi-coherent algebra sheaves.
-/

@[expose] public section

open CategoryTheory Limits
open SheafOfModules.RingedSite

universe u

namespace AlgebraicGeometry.Scheme.QcAlgebraUnder

/-- An algebra sheaf is finite when its underlying module over the structure sheaf is of finite
type. -/
abbrev finiteProperty (S : Scheme.{u}) :
    ObjectProperty (Under (schemeCommRingSheaf S)) :=
  fun A ↦
    ((restrictionAlong A.hom).obj
      (unitModule (Opens.grothendieckTopology S)
        (A.right : CategoryTheory.Sheaf
          (Opens.grothendieckTopology S) CommRingCat.{u}))).IsFiniteType

/-- A quasi-coherent algebra sheaf is finite exactly when its underlying module is of finite
type. -/
@[simp] theorem finiteProperty_iff (S : Scheme.{u}) (A : S.QcAlgebraUnder) :
    finiteProperty S A.obj ↔ (underlyingModule S A).IsFiniteType := Iff.rfl

end AlgebraicGeometry.Scheme.QcAlgebraUnder

end
