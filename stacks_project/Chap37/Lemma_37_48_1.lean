/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fppf.EtaleFiniteLocallyFreeRefinement
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u v

/- Lemma 37.48.1: every fppf cover of a scheme has a refinement whose maps factor,
with a common index, as surjective finite locally free morphisms followed by an étale
covering family. -/

