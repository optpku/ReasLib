/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle.Intersection
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

/- Lemma 43.19.4 (1): if two coherent sheaves on a nonsingular variety have
support dimensions at most `r` and `s`, and their common support has dimension
at most `r + s - X.dimension`, then their degree-`r` and degree-`s` associated
cycles intersect properly. -/

/- Lemma 43.19.4 (2): under the same support-dimension hypotheses, the
intersection of the associated cycles is the alternating sum of the associated
cycles of the Tor sheaves in degree `r + s - X.dimension`. -/

