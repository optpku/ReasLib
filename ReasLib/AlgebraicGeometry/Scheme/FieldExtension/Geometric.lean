/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Base change to an algebraic closure

For a scheme `X` over a field `k`, `SchemeOverField.geometricBaseChange` is the
pullback of `X` along `Spec (AlgebraicClosure k) ⟶ Spec k`.
`SchemeOverField.geometricToArithmeticHom` is the projection from this pullback
to the original scheme.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/-- The base change of a scheme over a field to an algebraic closure. -/
abbrev geometricBaseChange {k : Type u} [Field k] (X : SchemeOverField k) : Scheme.{u} :=
  FieldExtension.baseChange k (AlgebraicClosure k) X.hom

/-- The structure morphism from the geometric base change back to the original scheme. -/
abbrev geometricToArithmeticHom {k : Type u} [Field k] (X : SchemeOverField k) :
    geometricBaseChange X ⟶ X.left :=
  FieldExtension.toSource k (AlgebraicClosure k) X.hom

end AlgebraicGeometry.SchemeOverField
