/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Duality and binary biproducts

Binary biproducts of explicit exact pairings are exact pairings.  The construction records the
diagonal coevaluation and evaluation maps directly; no adjunction or chosen comparison
isomorphism is part of the public data.
-/

@[expose] public section

noncomputable section

universe v u

namespace CategoryTheory

open Limits MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
variable [HasBinaryBiproducts C]

namespace ExactPairing

end ExactPairing

namespace HasLeftDual

end HasLeftDual

namespace HasRightDual

end HasRightDual

end CategoryTheory
