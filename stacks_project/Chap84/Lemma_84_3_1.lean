/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sites.SchemeComparison

/-!
# Lemma 84.3.1

The inclusion of big sites `(Sch/S)_τ ⟶ (Spaces/S)_τ` along `ofOverFunctor S`
is special cocontinuous for `τ ∈ {étale, fppf, ph}`, and therefore identifies
the corresponding sheaf topoi.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 84.3.1: the canonical inclusion is special cocontinuous for the étale,
fppf, and ph topologies and identifies the corresponding sheaf topoi. The six
checks record these three comparisons and their direct-image equivalences. -/

