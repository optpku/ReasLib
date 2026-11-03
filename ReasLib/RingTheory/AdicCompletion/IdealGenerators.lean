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
@stack 090S
@stack 090T
# Finite-generator adic completeness interfaces

This leaf owns the finite-generator reductions for adic precompleteness,
completion surjectivity, and completeness monotonicity. The APIs are phrased
in Mathlib's canonical adic-completion predicates; chapter names remain
source-facing bridges.
-/

universe u v

section

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

namespace IsPrecomplete

end IsPrecomplete

namespace AdicCompletion

end AdicCompletion

namespace IsAdicComplete

end IsAdicComplete

end
