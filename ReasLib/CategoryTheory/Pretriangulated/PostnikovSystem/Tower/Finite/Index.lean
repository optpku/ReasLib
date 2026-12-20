/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Reversed Indices of Finite Postnikov Towers

Positions in a finite Postnikov row are ordered oppositely to tower stages.  This leaf exposes
that reindexing through `Fin.rev` and owns the normalization API used by all finite restriction
constructions.
-/

@[expose] public section

namespace CategoryTheory.PostnikovSystem.Tower.Finite

/-- The tower stage represented by a position in a reversed finite row. -/
@[stacks 0D8Z "reversed finite-row index of a Postnikov tower"]
def index {n : ℕ} (i : Fin n) : ℕ :=
  i.rev.1

end CategoryTheory.PostnikovSystem.Tower.Finite
