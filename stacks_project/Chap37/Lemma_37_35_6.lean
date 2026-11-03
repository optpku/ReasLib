/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Fiber
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 37.35.6: every étale neighbourhood of the distinguished point in the
fibre of `f` is dominated, by an open immersion of pointed étale
neighbourhoods, by the fibre of an étale neighbourhood of the original point. -/

