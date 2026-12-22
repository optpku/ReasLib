/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/
/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/
/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/
/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import Mathlib.Data.Fin.Basic

/-!
# Upper triangular index pairs

The weak inequality includes the diagonal. The strict inequality indexes pairs
of distinct coordinates in increasing order.
-/

@[expose] public section

namespace Fin

/-- Pairs of indices on or above the diagonal. -/
abbrev UpperTriangle (n : ℕ) := { p : Fin n × Fin n // p.1 ≤ p.2 }

/-- Pairs of indices strictly above the diagonal. -/
abbrev StrictUpperTriangle (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

namespace StrictUpperTriangle

/-- The first index in a strict index pair. -/
abbrev fst {v : ℕ} (p : StrictUpperTriangle v) : Fin v :=
  p.1.1

/-- The second index in a strict index pair. -/
abbrev snd {v : ℕ} (p : StrictUpperTriangle v) : Fin v :=
  p.1.2

/-- The two indices in a strict index pair are distinct. -/
theorem fst_ne_snd {v : ℕ} (p : StrictUpperTriangle v) :
    p.fst ≠ p.snd :=
  Fin.ne_of_lt p.2

/-- An ordered pair can only occur when the index set has at least two elements. -/
abbrev two_le {n : ℕ} (p : StrictUpperTriangle n) : 2 ≤ n :=
  Nat.succ_le_iff.mpr
    (Nat.lt_of_le_of_lt (Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt p.2)) p.1.2.isLt)

end StrictUpperTriangle

end Fin
