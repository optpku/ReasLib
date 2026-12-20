/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Finiteness
public import ReasLib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import ReasLib.AlgebraicTopology.SimplicialSet.DeltaOne.Endpoint
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Endpoints of the simplicial-interval copower

This module owns the two canonical endpoint maps into the simplicial cylinder and their
degreewise formulas.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.copower.deltaOne

variable {C : Type u} [Category.{v} C]
variable (X : SimplicialObject C)
variable [HasCopower (Δ[1] : SSet.{w}) X]

/-- The degreewise coproduct injection selecting the constant simplex at the vertex `i`. -/
@[stacks 019O "simplicial cylinder endpoint component"]
def endpointApp (i : Fin 2) (m : SimplexCategoryᵒᵖ) :
    X.obj m ⟶ (SimplicialObject.copower (Δ[1] : SSet.{w}) X).obj m :=
  Sigma.ι (fun _ : (Δ[1] : SSet.{w}).obj m ↦ X.obj m)
    (SSet.deltaOne.endpoint i m)

section ObjectVariable

variable {X Y : SimplicialObject C}

variable [HasCopowers (Δ[1] : SSet.{w}) C]

end ObjectVariable

end CategoryTheory.SimplicialObject.copower.deltaOne
