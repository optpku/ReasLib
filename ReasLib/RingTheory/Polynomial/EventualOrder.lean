/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Polynomial Degree from Eventual Order

Polynomial degree can be read from eventual inequalities along any sequence
tending to infinity.  The rational natural-cast specialization is the form
used by Hilbert and Hilbert--Samuel polynomial arguments.
-/

@[expose] public section

open Filter

universe u v

namespace Polynomial

variable {K : Type u} [NormedField K] [LinearOrder K] [IsStrictOrderedRing K]
  [OrderTopology K]
variable {ι : Type v} {l : Filter ι} {f : ι → K}

end Polynomial
