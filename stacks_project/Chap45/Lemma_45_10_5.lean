/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Trace.AlgHom
import StacksCheckRecall

@[expose] public section

universe u v w x

/- Lemma 45.10.5: corrected conclusion of Stacks tag 0FHT. Under the stated integral
trace relation, the two surjective maps have equal kernels. The source's literal equality
of maps is false: the identity and factor swap on `ℚ × ℚ` have identical traces. Its
primitive-idempotent argument proves equality of kernels, which is the correction checked
here; the authoritative source text is unchanged. -/

