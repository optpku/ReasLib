/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Cotensor.Object
public import ReasLib.AlgebraicTopology.SimplicialSet.DeltaOne.Endpoint
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 019W

# Cotensor-valued cosimplicial homotopies

This file uses the canonical standard-simplex endpoints to define the cotensor-valued homotopy
structure, its evaluation API, and the canonical reflexive and equality-transport constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe v u

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C]

section Homotopy

variable {U V : CosimplicialObject C}
variable [HasCotensor (Δ[1] : SSet.{0}) V]

namespace Homotopy

namespace refl

end refl

end Homotopy

end Homotopy

end CategoryTheory.CosimplicialObject
