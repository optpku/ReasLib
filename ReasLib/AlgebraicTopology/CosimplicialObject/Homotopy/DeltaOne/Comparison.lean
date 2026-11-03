/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.DeltaOne.Cotensor
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.DeltaOne.Relation
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.DeltaOne.Functoriality
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Relation
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Equiv

/-!
@stack 0FKJ

# Comparison with cotensor-valued cosimplicial homotopy

This module compares the componentwise and cotensor-valued homotopy relations and transfers
degreewise functoriality to the cotensor presentation. It is the only layer that needs both the
relation API and the cotensor conversion API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

universe u v u' v'

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]
variable {U V : CosimplicialObject C} {a b : U ⟶ V}

section

variable [HasCotensor (Δ[1] : SSet.{0}) V]

namespace IsHomotopyEquivalence.cotensor

end IsHomotopyEquivalence.cotensor

end

section Functoriality

variable [HasCotensor (Δ[1] : SSet.{0}) V]

end Functoriality

end CategoryTheory.CosimplicialObject
