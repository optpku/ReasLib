/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Cotensor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of cotensor-valued cosimplicial homotopies

This file owns precomposition, postcomposition, and their combined action on homotopies.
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

variable {a b : U ⟶ V} {T W : CosimplicialObject C}

namespace precomp

end precomp

namespace postcomp

end postcomp

end Homotopy

end Homotopy

end CategoryTheory.CosimplicialObject
