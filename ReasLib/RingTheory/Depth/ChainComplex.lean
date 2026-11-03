/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.Bounded
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise
public import ReasLib.RingTheory.Depth

/-!
# Depth and homology of chain complexes

The acyclicity lemma bounds the depth of the last potentially nonexact
homology group from termwise depth bounds on the finite tail of a
bounded-above complex.

@stack 00N0
-/

@[expose] public section

open scoped ENat

universe u v

namespace ChainComplex

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end ChainComplex
