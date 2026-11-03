/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfect-field Frobenius criteria

@stack 030Z

The Frobenius formulation is the reusable owner-level interface.  The
characteristic-zero/positive-characteristic split is retained as a thin
source-facing companion with an ordinary natural-number prime, rather than a
subtype carrying repeated projections.
-/

@[expose] public section

universe u

namespace PerfectField

variable {K : Type u} [Field K]

end PerfectField
