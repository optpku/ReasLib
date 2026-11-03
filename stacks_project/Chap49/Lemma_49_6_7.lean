/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Module.RelativeDualizing.NoetherPairing.TraceElement
public import stacks_project.Chap49.Definition_49_4_1_TraceElement

@[expose] public section

open AlgebraicGeometry

universe u

namespace Algebra.RelativeDualizingModule

/- Lemma 49.6.7 (1): for a chosen finite-model presentation `A → B' → B` of a
flat quasi-finite homomorphism of Noetherian rings, evaluation at a trace element
after the isomorphism from the annihilator `J` to `Module.Dual B ω_{B/A}` agrees
with multiplication `J → B`. -/

/- Lemma 49.6.7 (2): for a chosen finite-model presentation `A → B' → B` of a
flat quasi-finite homomorphism of Noetherian rings, the Noether different is the
image of evaluation at the trace element on `Module.Dual B ω_{B/A}`. -/

end Algebra.RelativeDualizingModule
