/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GeneralLinear.Determinant
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeneralLinear
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MultiplicativeGroup
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization

/-!
# Determinant of the general linear algebraic space

The determinant morphism of group algebraic spaces `GLₙ,B ⟶ 𝔾ₘ,B` over an algebraic
space `B` is the base change of the scheme-level determinant `GLₙ,S ⟶ 𝔾ₘ[S]`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped AlgebraicGeometry CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.GeneralLinear.Determinant

end AlgebraicGeometry.AlgebraicSpace.GeneralLinear.Determinant
