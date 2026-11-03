/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Tail.Core
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Representation properties for tails of directed ring direct limits

This leaf records stage-representation and common-stage existence results.  It
depends only on the canonical comparison layer and does not own a particular
identification of the full direct limit with another colimit.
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
