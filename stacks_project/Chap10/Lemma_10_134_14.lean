/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.Stability
import StacksCheckRecall

/-!
@stack 00S3
-/

@[expose] public section

/- Lemma 10.134.14 [stacks 00S3]: canonical recall of the stable biproduct
isomorphism induced by a homotopy equivalence of chain complexes concentrated
in degrees `0` and `1`.  The reusable owner is the neutral
`CategoryTheory.ChainComplex.HomotopyEquiv` API. -/

#check @CategoryTheory.ChainComplex.HomotopyEquiv.toShortComplex
#check @CategoryTheory.ChainComplex.HomotopyEquiv.stableBiprodHom

