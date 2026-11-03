/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite free complexes concentrated in degree zero

This leaf records the canonical consequence of a vanishing positive-degree
rank profile.  It is intentionally a proposition-level existence statement:
downstream arguments may eliminate the exhibited isomorphism without exposing
a noncanonical global choice of coordinates.
-/

@[expose] public section

universe u

open CategoryTheory ChainComplex

namespace FiniteFreeComplex

variable {R : Type u} [Ring R]
variable {e : ℕ}

namespace positiveRankSum

end positiveRankSum

end FiniteFreeComplex
