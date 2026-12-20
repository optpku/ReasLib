/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Module.DirectSumDevissage.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Successive quotients of a direct-sum dévissage

The complement chosen at a successor stage is not canonical.  This leaf therefore exposes only
the deterministic index and quotient types, together with the resulting existence theorem; a
chosen family of complements remains proof-local.
-/

open scoped DirectSum Ordinal

universe u v w

namespace DirectSumDevissage

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The ordinal indices of the successor stages of a direct-sum dévissage. -/
@[stacks 058V "successor-stage indices of a direct-sum devissage"]
abbrev successorIndex (D : DirectSumDevissage.{u, v, w} R M) : Type (w + 1) :=
  { α : Ordinal.{w} // α + 1 < D.length }

/-- The quotient contributed by a successor stage of a direct-sum dévissage. -/
@[stacks 058V "successive quotient of a direct-sum devissage"]
abbrev successiveQuotient (D : DirectSumDevissage.{u, v, w} R M)
    (α : D.successorIndex) : Type v :=
  D.stages (α.1 + 1) ⧸ D.predecessorStage α.1

end DirectSumDevissage
