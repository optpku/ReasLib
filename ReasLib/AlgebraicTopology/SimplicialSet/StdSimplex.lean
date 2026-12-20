/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 017F

# Nondegenerate simplices of the standard simplex

This file records reusable source-independent consequences of the canonical standard-simplex
API.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u

namespace SSet.stdSimplex

namespace zeroObjEquiv

/-- The unique zero-simplex value has the canonical point as its coordinate. -/
@[stacks 017F "zero-simplex coordinate"]
def toFun {Delta : SimplexCategoryᵒᵖ} (_ : (Δ[0] : SSet.{u}).obj Delta) : PUnit.{u + 1} :=
  PUnit.unit

/-- The canonical point determines the constant simplex in every degree of `Δ[0]`. -/
@[stacks 017F "zero-simplex inverse coordinate"]
def invFun (Delta : SimplexCategoryᵒᵖ) (_ : PUnit.{u + 1}) :
    (Δ[0] : SSet.{u}).obj Delta :=
  const 0 0 Delta

end zeroObjEquiv

end SSet.stdSimplex
