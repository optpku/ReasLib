/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.Basic
public import ReasLib.LinearAlgebra.Matrix.MinorIdeal.Rank
public import ReasLib.RingTheory.Depth

/-!
# Buchsbaum--Eisenbud exactness criterion

@stack 00N1

The depth formulation is the reusable owner.  The regular-sequence statement
is retained as a source-facing companion without introducing a redundant
wrapper predicate.
-/

@[expose] public section

universe u

namespace FiniteFreeComplex

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {e : ℕ}

end FiniteFreeComplex
