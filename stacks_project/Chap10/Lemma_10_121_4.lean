/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Lattice.Length
import StacksCheckRecall

/-!
# Lattices over one-dimensional Noetherian local domains

@stack 02MF
-/

@[expose] public section

/- Lemma 10.121.4 (1): the over-lattice, finite-length, and finite-module conditions are
equivalent. -/

/- Lemma 10.121.4 (2): a submodule is a lattice exactly when its quotient has finite length. -/

/- Lemma 10.121.4 (3): intersections and sums of lattices are lattices. -/

@[stacks 02MF "(3), sum"]
#check @Submodule.IsLattice.sup

/- Lemma 10.121.4 (4): quotient length is additive along a chain of lattices. -/

/- Lemma 10.121.4 (5): the common length difference may be computed using any lower lattice, the
intersection and sum, or any upper lattice. -/

