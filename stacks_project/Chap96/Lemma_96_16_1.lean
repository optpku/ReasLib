/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Cohomology
import StacksCheckRecall

/-!
# Objectwise cohomology and restriction

The big-site and small-étale comparisons hold for abelian sheaves and for
modules through their underlying abelian sheaves.
-/

open AlgebraicGeometry CategoryTheory GroupoidsOver

universe u

/- Lemma 96.16.1: objectwise cohomology agrees with cohomology of inverse image
on the big site, and in the étale case with cohomology of small étale restriction.
The final two checks retain the corresponding structure-sheaf module cases. -/

