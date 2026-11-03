/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flat.Locus
import StacksCheckRecall

@[expose] public section

/-!
# Theorem 10.129.4

@stack 00RC
-/

/- Theorem 10.129.4, tag `00RC`, is a canonical recall: the flatness locus is the neutral
owner `Module.flatOverBaseLocus`, and its finite-presentation openness theorem is
`Module.isOpen_flatOverBaseLocus_of_finitePresentation`. -/
@[stacks 00RC "flatness locus owner"]
#check @Module.flatOverBaseLocus

