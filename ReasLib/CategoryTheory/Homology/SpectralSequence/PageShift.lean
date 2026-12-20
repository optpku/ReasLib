/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Data.PNat.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Page-Dependent Autoequivalence Shifts

This module provides the page-indexed autoequivalence family obtained from an initial shift and a
fixed derivation shift.  It is independent of any particular source of a spectral sequence, such
as an exact couple.
-/

@[expose] public section

noncomputable section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace ShiftedSpectralSequence

/-- Remark 12.21.5 (Variant) (tag `0AMJ`): the shift on page `r`, obtained by starting with `S`
and postcomposing once with `T` at every derivation step. -/
@[stacks 0AMJ "page shift"]
def pageShift (S T : C ≌ C) (r : ℕ+) : C ≌ C :=
  Nat.rec S (fun _ e ↦ e.trans T) r.natPred

namespace PageShift

end PageShift

/-- The zero-based shift family: page zero carries `S`, and each positive page carries one
additional copy of `T` for each page step, starting with `T ∘ S` on page one. -/
@[stacks 0AMK "zero-based page shift"]
def zeroPageShift (S T : C ≌ C) (r : ℕ) : C ≌ C :=
  match r with
  | 0 => S
  | r + 1 => pageShift (S.trans T) T ⟨r + 1, Nat.succ_pos _⟩

namespace ZeroPageShift

end ZeroPageShift

end ShiftedSpectralSequence
end CategoryTheory
