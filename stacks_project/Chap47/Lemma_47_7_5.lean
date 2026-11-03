/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.MatlisDuality.Completion
import StacksCheckRecall

@[expose] public section

universe u v

/- Lemma 47.7.5: For a Noetherian local ring `R` and an injective hull `E` of its
residue field, the canonical action identifies the maximal-ideal-adic completion of
`R` with `Module.End R E`. -/

