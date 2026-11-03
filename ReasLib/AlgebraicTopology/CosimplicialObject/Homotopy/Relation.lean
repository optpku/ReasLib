/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Functoriality
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 019W

# The cosimplicial homotopy relation

This file owns the directed cotensor-valued relation and its finite-zigzag equivalence closure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe v u v' u'

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C]

section Homotopy

variable {U V : CosimplicialObject C}
variable [HasCotensor (Δ[1] : SSet.{0}) V]

end Homotopy

end CategoryTheory.CosimplicialObject
