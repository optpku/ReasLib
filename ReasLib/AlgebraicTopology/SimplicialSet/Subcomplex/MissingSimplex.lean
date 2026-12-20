/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Missing nondegenerate simplices of a subcomplex

This file develops the order-theoretic API for the type `SSet.Subcomplex.N` of nondegenerate
simplices missing from a subcomplex. It is independent of finite filtrations and pushout
arguments.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u

namespace SSet.Subcomplex.N

variable {V : SSet.{u}} {U W : V.Subcomplex}

/-- The boundary of the missing simplex `x` is already contained in the subcomplex `U`. -/
@[stacks 018S "boundary of a missing simplex lies in the subcomplex"]
abbrev boundaryRangeLE (x : U.N) : Prop :=
  Subcomplex.range (∂Δ[x.dim].ι ≫ yonedaEquiv.symm x.simplex) ≤ U

/-- A missing simplex has minimal dimension among all simplices missing from the same
subcomplex. -/
@[stacks 018S "minimal dimension among missing simplices"]
def IsMinDim (x : U.N) : Prop :=
  ∀ y : U.N, x.dim ≤ y.dim

namespace IsMinDim

end IsMinDim

end SSet.Subcomplex.N
