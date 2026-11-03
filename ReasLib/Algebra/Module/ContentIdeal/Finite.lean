/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Defs
public import ReasLib.Algebra.Module.ContentIdeal
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finiteness of content ideals

@stack 0ASB
-/

universe u v

namespace IsContentIdeal

variable {A : Type u} {M : Type v}
variable [CommSemiring A] [AddCommMonoid M] [Module A M]

-- Proof strategy: expand `hI.mem` with `Submodule.mem_ideal_smul_span_iff_exists_sum`; the
-- finitely many coefficients span an ideal `J ≤ I` still containing `x`, and `hI.le` gives
-- `I ≤ J`.

end IsContentIdeal
