/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.CycleGroup.FlatBaseChange.AssociatedCycle

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- Lemma 42.67.3 (1): flat base change compatible with dimension functions up
to `c` sends a closed subscheme of relative `δ`-dimension at most `k` to one
of relative `δ'`-dimension at most `k + c`. -/

/- Lemma 42.67.3 (2): the degree-`k + c` cycle of a base-changed closed
subscheme is the dimension-shifted flat pullback of its degree-`k` cycle. -/

/- Lemma 42.67.3 (3): flat base change compatible with dimension functions up
to `c` sends the support of a coherent module of relative `δ`-dimension at
most `k` to support of relative `δ'`-dimension at most `k + c`. -/

/- Lemma 42.67.3 (4): dimension-shifted flat pullback carries the degree-`k`
associated cycle of a coherent module to the degree-`k + c` associated cycle
of its base change. -/

