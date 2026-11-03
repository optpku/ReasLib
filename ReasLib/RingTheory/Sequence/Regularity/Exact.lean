/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Regular Sequences in Short Exact Sequences

@stack 0F1T

This leaf records the extension property for regular sequences in a short
exact sequence of modules.
-/

universe u v

namespace CategoryTheory.ShortComplex.ShortExact

open RingTheory.Sequence

variable {R : Type u} [CommRing R]
variable {S : ShortComplex (ModuleCat.{v} R)}
variable {rs : List R}

end CategoryTheory.ShortComplex.ShortExact
