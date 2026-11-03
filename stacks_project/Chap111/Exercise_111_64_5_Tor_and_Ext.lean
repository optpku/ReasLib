/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.Tor
public import ReasLib.RingTheory.LocalRing.Ext
import StacksCheckRecall

@[expose] public section

universe u

open IsLocalRing CategoryTheory CategoryTheory.Abelian

/- Positive exponents are necessary: at `n = 0`, `A ⧸ maximalIdeal A ^ n` is zero,
whereas `Ideal.AssociatedGraded.piece (maximalIdeal A) A 0` is the residue field. -/

/- Exercise 111.64.5 (Tor and Ext) (1): the first Tor module has residue-field dimension
`φ(n)`, the dimension of the degree-`n` associated graded piece, for `1 ≤ n`. -/

/- Exercise 111.64.5 (Tor and Ext) (2): the first Ext group has residue-field dimension
`φ(n)`, the dimension of the degree-`n` associated graded piece, for `1 ≤ n`. -/

