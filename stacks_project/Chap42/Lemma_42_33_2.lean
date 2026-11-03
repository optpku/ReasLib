/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

/- Lemma 42.33.2: flat pullback along a flat morphism of relative dimension `r`
defines a bivariant class of degree `-r`. -/

