/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Positive
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sequential reindexing of positive inverse systems

The positive index `ℕ+` and the ordinary sequential index `ℕ` differ only by the shift
`n ↦ n + 1`.  This file owns the canonical categorical reindexing, so concrete positive
systems do not need to rebuild an `ofOpSequence` by hand.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

universe v u

namespace CategoryTheory.PNatInverseSystem

variable {C : Type u} [Category.{v} C]

/-- The index equivalence from `ℕᵒᵖ` to `OrderDual ℕ+`, induced by `n ↦ n + 1`. -/
def indexEquivalence : ℕᵒᵖ ≌ OrderDual ℕ+ :=
  (OrderIso.pnatIsoNat.symm.equivalence.op).trans (orderDualEquivalence ℕ+).symm

/-- Reindex a positive inverse system along the canonical positive-to-sequential equivalence. -/
abbrev toSequential (F : PNatInverseSystem C) : SequentialInverseSystem C :=
  indexEquivalence.functor ⋙ F

/-- Reindexing a positive inverse system by `n ↦ n + 1` does not change its limit. -/
noncomputable def toSequentialLimitIso (F : PNatInverseSystem C) [HasLimit F] :
    limit F.toSequential ≅ limit F :=
  HasLimit.isoOfEquivalence indexEquivalence (Iso.refl _)

end CategoryTheory.PNatInverseSystem
