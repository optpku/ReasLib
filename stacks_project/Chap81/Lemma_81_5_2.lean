/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesModification
import StacksCheckRecall

/-!
# Étale gluing along a proper modification

The source statement is recorded using the canonical base-change comparison.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 81.5.2: A proper morphism that is an isomorphism outside a closed
subspace induces an equivalence from étale spaces over the base to compatible
pairs over the modification and the closed subspace. -/

