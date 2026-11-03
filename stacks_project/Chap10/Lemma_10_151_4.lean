/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Unramified.Diagonal
import StacksCheckRecall

/-! @stack 02FL -/

@[expose] public section

open scoped TensorProduct

universe u v

namespace Algebra.FormallyUnramified

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
variable [Algebra.Unramified R S]

/- Lemma 10.151.4: for an unramified ring map, tensor multiplication is
localization away from an idempotent cutting out the diagonal. -/

end Algebra.FormallyUnramified
