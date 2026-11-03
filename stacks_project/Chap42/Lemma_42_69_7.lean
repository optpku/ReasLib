/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.FilteredK0.FirstChern

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

/- Lemma 42.69.7: for a coherent module whose support has relative dimension at most
`k + 1`, its filtered Grothendieck class change under an invertible tensor twist is the
image of the first Chern class capped with its degree-`k + 1` associated cycle. -/

/- The same tensor-difference class belongs to the image of the degree-`k` graded
Grothendieck group. -/

