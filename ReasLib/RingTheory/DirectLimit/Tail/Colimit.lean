/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Tail.Core
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Colimit transport for tails of directed ring direct limits

This leaf transports a chosen full-colimit identification across the canonical
tail equivalence.  It is separate from the core comparison and representation
properties so consumers that already have a target colimit need only this
small layer.
-/

@[expose] public section

universe u v w

noncomputable section

namespace Ring.DirectLimit

namespace Tail

variable {I : Type u} [Preorder I]
variable {G : I → Type v} [∀ i, CommRing (G i)]

end Tail

end Ring.DirectLimit
