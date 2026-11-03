/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Cotensor.Base
import StacksCheckRecall

/-!
@stack 019V
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe w v u

variable {C : Type u} [Category.{v} C]
variable (U : SSet.{w}) (V : CosimplicialObject C)
variable [HasFiniteProducts C]
variable [U.ObjFinite] [U.Nonempty]
variable {m n : SimplexCategory} (f : m ⟶ n) (u : U.obj (op n))

/- Definition 14.14.1 (1): the value in degree `n` is the product of copies of `V.obj n`
indexed by the simplices `U.obj (op n)`. -/

/- Definition 14.14.1 (2): a cosimplicial structure map reindexes by `U.map f.op` and applies
`V.map f` to every factor. -/

