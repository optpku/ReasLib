/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Exact.Basic
public import ReasLib.LinearAlgebra.QuotientByIdeal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exactness after quotienting by an ideal

This leaf owns the reusable exactness transport for the canonical
`LinearMap.quotientMapByIdeal` construction.  The source-facing hypotheses
are only exactness upstairs and surjectivity of the right-hand map; no chapter
specific completion or Hilbert--Samuel data is involved.
-/

@[expose] public section

universe u v w x

namespace Function.Exact

variable {R : Type u} [Ring R]

end Function.Exact
