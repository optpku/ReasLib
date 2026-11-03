/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.LinearAlgebra.LinearMap.Frobenius
import StacksCheckRecall

@[expose] public section

universe u v

namespace LinearMap.Frobenius

variable {k : Type u} {V : Type v} {p : ℕ}
variable [Field k] [IsAlgClosed k] [Fact p.Prime] [CharP k p]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/- Lemma 59.63.2 -/

end LinearMap.Frobenius
