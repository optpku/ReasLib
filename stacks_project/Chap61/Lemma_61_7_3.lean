/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.IndEtale.Composition
import StacksCheckRecall

universe u v w

@[expose] public section

/- Lemma 61.7.3: if ring maps `A → B` and `B → C` are ind-étale, then the
composite `A → C` is ind-étale. Canonical owner: `RingHom.IndEtale.comp`. -/

