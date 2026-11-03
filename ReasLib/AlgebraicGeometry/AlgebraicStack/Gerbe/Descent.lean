/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Gerbe
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyOfFinitePresentation

/-!
# Descent of gerbes of algebraic stacks along fppf morphisms

For `f : X ⟶ Y` and a surjective, flat, locally of finite presentation
base-change morphism `g : Z ⟶ Y`, being a gerbe after base change along `g`
implies that `f` is a gerbe over `Y`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Bicategory
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Gerbe

end AlgebraicGeometry.AlgebraicStack.Gerbe
