/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Perfect.VectorBundleLocus

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- Lemma 36.32.3: for a proper finitely presented morphism `f` and a finitely presented
module `ℱ` flat over the base, there is an open locus on which every base-changed derived
pushforward of `ℱ` is a vector bundle of rank `r` placed in degree `i`. -/

