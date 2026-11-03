/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.End.FiniteLength
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 15.121.1 (0GSY)

This source file keeps the legacy repository path `Lemma_15_121_1`.  The concrete finite-length
endomorphism invariants and their short-exact API are owned by
`ReasLib.Algebra.Module.End.FiniteLength`.

@stack 0GSY
-/

/- Lemma 15.121.1 (1): the determinant is multiplicative in a compatible short exact
sequence. -/

/- Lemma 15.121.1 (2): the trace is additive in a compatible short exact sequence. -/

/- Lemma 15.121.1 (3): the characteristic polynomial is multiplicative in a compatible short
exact sequence. -/

#check @Module.End.toPolynomialModule
#check @Module.End.StableCompositionSeries.factorMap
#check @Module.End.finiteLengthDeterminant
#check @Module.End.finiteLengthTrace

#print axioms Module.End.StableCompositionSeries.factorMap
#print axioms Module.End.finiteLengthDeterminant

end
