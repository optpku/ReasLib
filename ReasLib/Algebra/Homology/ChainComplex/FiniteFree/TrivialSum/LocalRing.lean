/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.Basic
public import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.TrivialSum
public import ReasLib.RingTheory.Depth.Ext
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Trivial finite free sums over local rings

The public statements use `FiniteFreeComplex.ExactInPositiveDegrees`, so the
display bound and the chain-complex exactness convention remain encapsulated
by the finite-free-complex owner.
-/

@[expose] public section

universe u

namespace FiniteFreeComplex

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {e : ℕ}

end FiniteFreeComplex
