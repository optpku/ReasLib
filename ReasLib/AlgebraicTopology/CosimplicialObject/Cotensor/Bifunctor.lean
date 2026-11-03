/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Cotensor.Index
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The unrestricted cosimplicial cotensor bifunctor
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C]
variable [HasCotensors.OfIndex (𝟭 SSet.{w}) C]

end CategoryTheory.CosimplicialObject
