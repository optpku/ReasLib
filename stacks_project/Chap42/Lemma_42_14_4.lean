/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback.AssociatedCycle

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

/- Lemma 42.14.4 (1): flat pullback by a morphism of relative dimension `r`
sends a closed subscheme of `δ`-dimension at most `k` to one of dimension at
most `k + r`. -/

/- Lemma 42.14.4 (2): the degree-`k + r` cycle of the inverse-image closed
subscheme is the flat pullback of its degree-`k` cycle. -/

/- Lemma 42.14.4 (3): flat pullback by a morphism of relative dimension `r`
sends the support of a coherent module of `δ`-dimension at most `k` to one of
dimension at most `k + r`. -/

/- Lemma 42.14.4 (4): flat pullback of the degree-`k` cycle associated to a
coherent module is the degree-`k + r` cycle associated to its pulled-back
module. -/

end AlgebraicGeometry
