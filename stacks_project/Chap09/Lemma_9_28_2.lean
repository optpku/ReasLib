/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Frobenius.SeparableRoots
import StacksCheckRecall

@[expose] public section

/- Lemma 9.28.2 (Tag 031V): a root of a separable polynomial over a characteristic-`p` field
whose coefficients are `p`th powers is itself a `p`th power. The general Frobenius-image and
minimal-polynomial forms are owned by `FieldExtension`. -/
#check Polynomial.Frobenius.range

#check FieldExtension.Frobenius.memPowRangeOfIsRoot
#check FieldExtension.Frobenius.existsPthRootOfIsRoot

