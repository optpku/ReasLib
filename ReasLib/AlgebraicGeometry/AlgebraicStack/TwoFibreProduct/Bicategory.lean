/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.TwoFibreProduct
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Bicategory
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit

/-!
# 2-fibre products of algebraic stacks

If `X`, `Y`, `Z` are algebraic stacks over a scheme `S` and `f : X ⟶ Z`,
`g : Y ⟶ Z` are 1-morphisms, then the 2-fibre product of `f` and `g` is an
algebraic stack, and is a 2-fibre product in the 2-category of algebraic stacks
over `(Sch/S)_fppf`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace AlgebraicStacks

namespace twoFibreProduct

end twoFibreProduct

end AlgebraicStacks

end AlgebraicGeometry
