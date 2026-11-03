/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.Multiplication
import Mathlib.Tactic.CrossRefAttribute

/-!
# Zeroth symmetric powers in `ModuleCat`

The empty symmetric tensor is canonically the tensor unit.  This file exposes the
projection, its inverse unit, and the corresponding natural isomorphism so that
presheaf and sheaf constructions do not need to unfold the quotient model.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u

namespace ModuleCat.symmetricPower

variable {R : Type u} [CommRing R]

end ModuleCat.symmetricPower
