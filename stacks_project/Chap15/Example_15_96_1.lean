/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.Counterexample
import StacksCheckRecall

/-!
# Example 15.96.1

The Berthelot--Ogus endofunctor acts on the regular domain of integer-indexed
cochain complexes.  The shared counterexample owner records the displayed
post-eta triangle explicitly: its first vertex is the degree-`1` single
complex on `(f)`, its cone is `A ⟶ (f)`, and its first map is multiplication
by `f` on `(f)`.  The `shiftIso` datum is the shift identification used by the
last map.  For a nonunit nonzerodivisor, this triangle is not distinguished.

@stack 0GSN
-/

@[stacks 0GSN "category of f-torsion-free modules"]
#check @CochainComplex.BerthelotOgus.Int.Counterexample.moduleProperty

@[stacks 0GSN "homotopy category of f-torsion-free modules"]
#check @CochainComplex.BerthelotOgus.Int.Counterexample.KCategory

@[stacks 0GSN "multiplication into the principal ideal"]
#check @CochainComplex.BerthelotOgus.Int.Counterexample.idealMul

@[stacks 0GSN "multiplication on the principal ideal"]
#check @CochainComplex.BerthelotOgus.Int.Counterexample.idealSelfMul

