/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.Jacobson
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.96.6
@stack 05GI
-/

-- Declarations for this item will be appended below by the statement pipeline.

/- Lemma 10.96.6 (1): an element of the `I`-adic completion whose image in `R ⧸ I` is a unit is
already a unit in the completion. -/

/- Lemma 10.96.6 (5): the kernel of the canonical projection `R^∧ → R ⧸ I` is contained in the
Jacobson radical of the `I`-adic completion. -/

/- Lemma 10.96.6 (4): the extended ideal `I R^∧` is contained in the Jacobson radical of the
`I`-adic completion. -/

/- Lemma 10.96.6 (3): every element of the `I`-adic completion congruent to `1` modulo the
extended ideal `I R^∧` is a unit. -/

/- Lemma 10.96.6 (2): an element of `R` congruent to `1` modulo `I` maps to a unit in the
`I`-adic completion. -/

@[stacks 05GI "unit detection in the first quotient"]
#check @AdicCompletion.evalOneₐ_surjective

@[stacks 05GI "Jacobson radical unit criterion"]
#check @Ideal.isUnit_of_sub_one_mem_jacobson_bot
