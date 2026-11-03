/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.SectionsWithSupport
import StacksCheckRecall

/-!
# Injectivity of sections with support along a closed immersion
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 69.9.1: sections of an injective abelian sheaf supported on a closed
subspace form an injective abelian sheaf on the closed subspace's small étale site. -/

