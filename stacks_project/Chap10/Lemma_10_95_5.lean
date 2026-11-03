/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.CountablyGenerated.BaseChange.DirectSum
import StacksCheckRecall

/-!
# Countably generated submodules and direct sums after base change

@stack 05A8
-/

@[expose] public section

universe u v w x

open scoped TensorProduct

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {I : Type x}

/- Lemma 10.95.5 (05A8): for an internal direct-sum decomposition of `S ⊗[R] M` into
countably generated submodules, every countably generated submodule of `M` has a countably
generated enlargement whose scalar extension is a sum of a subfamily. -/

end

