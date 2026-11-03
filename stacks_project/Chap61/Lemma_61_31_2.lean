/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.ChangeOfUniverse

/-!
# Lemma 61.31.2

Nested chosen small pro-étale sites induce a retraction of topoi and preserve
abelian sheaf cohomology under restriction, pushforward, and pullback.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigProetaleSite
open scoped MorphismOfTopoiIn

noncomputable section

universe u v w

/- Lemma 61.31.2 -/

