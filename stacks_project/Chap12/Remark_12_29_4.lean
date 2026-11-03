/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ZeroFunctor
public import ReasLib.CategoryTheory.Adjunction.Abelian
import StacksCheckRecall

@[expose] public section

open CategoryTheory

/- Remark 12.29.4 (1) [03B9]: the source's zero-object detection condition is the canonical
kernel inclusion `v.kernel ≤ IsZero`. -/

/- Remark 12.29.4 (2) [03B9]: the two positive zero-functor properties and the two failure
criteria are category-general; the regular `ZMod 2`-module supplies the concrete nonzero witness.
-/

@[stacks 03B9 "(2)"]
#check ModuleCat.ZeroFunctor.zModTwo_regular_not_isZero

