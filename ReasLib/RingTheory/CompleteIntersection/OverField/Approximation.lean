/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Algebra.Subalgebra.Directed
public import ReasLib.RingTheory.CompleteIntersection.OverField.AtPrime

/-!
# Complete-intersection approximation of field extensions

This leaf owns the finite-subset and directed-family approximation of an
arbitrary field extension by global complete-intersection subalgebras.
-/

@[expose] public section

namespace IsGlobalCompleteIntersection

universe u v

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

end IsGlobalCompleteIntersection
