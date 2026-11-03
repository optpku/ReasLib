/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Ind

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.QcAlgebraUnder

/-- The property of an algebra sheaf of being quasi-coherent and finitely presentable. -/
abbrev finitelyPresentableProperty (S : Scheme.{u}) :
    ObjectProperty (Under (schemeCommRingSheaf S)) :=
  fun B ↦ qcAlgebraUnderProperty S B ∧ IsFinitelyPresentable.{u} B

end AlgebraicGeometry.Scheme.QcAlgebraUnder

end
