/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.DeltaOne.Endpoint
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Homotopy
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Projection
public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv
public import ReasLib.AlgebraicTopology.SimplicialSet.DeltaOne.Homotopy

/-!
@stack 019O

# Contractions of the simplicial-interval copower

This module relates the cylinder endpoints to the canonical copower projection and lifts the
maximum and minimum homotopies of `Δ[1]` to contractions of the simplicial cylinder.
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

end CategoryTheory.SimplicialObject.copower.deltaOne
