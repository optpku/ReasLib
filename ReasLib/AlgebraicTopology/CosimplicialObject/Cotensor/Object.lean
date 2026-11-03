/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Cotensor.Base
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cotensor functoriality in the cosimplicial object

This leaf owns maps and the endofunctor obtained by fixing the simplicial-set index.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C]

namespace cotensor

variable (U : SSet.{w}) {V W : CosimplicialObject C}

end cotensor

section ObjectVariableFunctor

variable (U : SSet.{w})
variable [HasCotensors U C]

end ObjectVariableFunctor

end CategoryTheory.CosimplicialObject
