/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Ind

/-!
# Finitely presentable quasi-coherent algebra sheaves

For a scheme `S`, a sheaf of commutative algebras over its structure sheaf is an
object of the undercategory of that sheaf. The object property
`finitelyPresentableProperty` asks that the algebra sheaf be quasi-coherent and
finitely presentable in this undercategory. Categorical finite presentability means
that morphisms out of the object commute with filtered colimits.
-/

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
