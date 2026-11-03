/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
@stack 031D
# Hausdorff adic modules

This leaf owns the converse of Mathlib's intersection formula for adic
Hausdorffness. The proposition is independent of finite generation and
completeness, so finite-module and derived-completeness entries can reuse it
without a chapter dependency.
-/

universe u v

section

open scoped BigOperators

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

namespace IsHausdorff

end IsHausdorff

end
