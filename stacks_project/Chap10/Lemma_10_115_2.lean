/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.NoetherNormalization.Triangular
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.115.2

@stack 051N

The reusable owner is valid over commutative semirings. Its support witness
also implies the source's explicit nonvanishing condition on the leading
coefficient, so no `Fin`-specific chapter wrapper is needed.
-/

#check @MvPolynomial.NoetherNormalization.DominatingWeights
#check @MvPolynomial.NoetherNormalization.addShear
#check @MvPolynomial.NoetherNormalization.lastVariablePolynomial
#check @MvPolynomial.Fin.lastVariableEquiv
