/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Sequence.Regularity.Append

/-!
# Permutable regular sequences

This leaf relates permutation-invariant regularity of a finite list to its
ordered sublists and to the coordinate sequence in a multivariable polynomial
ring.  The module-valued permutation criterion is kept separate from the
self-module polynomial comparison.

@stack 07DW
-/

@[expose] public section

universe u v

namespace RingTheory.Sequence.IsRegular

variable {R : Type u} [CommRing R]

end RingTheory.Sequence.IsRegular
