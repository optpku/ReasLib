/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.TwoFibreProduct.Bicategory
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

/- Lemma 94.14.3 (1): let `S` be a scheme contained in `Sch_fppf`. Let `X`, `Y`,
`Z` be algebraic stacks over `S`. Let `f : X ⟶ Z`, `g : Y ⟶ Z` be 1-morphisms of
algebraic stacks. Then the 2-fibre product `X ×_{f, Z, g} Y` is an algebraic
stack. -/

/- Lemma 94.14.3 (2): the 2-fibre product `X ×_{f, Z, g} Y` is also the 2-fibre
product in the 2-category of algebraic stacks over `(Sch/S)_fppf`. -/

