/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.PseudoCoherent
import StacksCheckRecall

/-!
# Lemma 15.98.1: pseudo-coherent derived inverse limits

The reusable statement is expressed directly through `ModuleCat.DerivedTower`, its Cartesianity
predicate, and the canonical homotopy-limit API.

@stack 0CQF
-/

@[expose] public section

open CategoryTheory

/- Lemma 15.98.1 (1), tag `0CQF`: the homotopy limit of the stated Cartesian tower is
pseudo-coherent. -/

/- Lemma 15.98.1 (2), tag `0CQF`: base change of a presented homotopy limit recovers every
stage. -/

/- The presentation-independent form of Lemma 15.98.1 (2). -/

end
