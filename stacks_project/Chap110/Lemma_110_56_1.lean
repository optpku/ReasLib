/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FlatCover
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

/- Lemma 110.56.1: an fpqc sheaf with representable diagonal admits a
surjective, flat, universally open, quasi-compact scheme cover but no
representable surjective étale atlas. Since fpqc descent implies fppf descent,
the negative atlas clause expresses precisely non-algebraicity. -/

