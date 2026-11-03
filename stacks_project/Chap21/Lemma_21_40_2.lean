/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryHomology.Bar.LeftDerived
import StacksCheckRecall

@[expose] public section

/-!
# Fiber homology computes derived projection lower shriek

The reusable construction and comparison API lives in
`ReasLib.CategoryTheory.Fibered.CategoryHomology.Bar`.  This chapter file records the source
statement and its projective computational specialization.
-/

open CategoryTheory

/- Lemma 21.40.2 (08PJ): for a fibered category `X` over a Grothendieck site `J`, the universal
homological delta functor extending projection lower shriek has degree `n` canonically isomorphic
to the sheafification of degree-`n` fiber category homology. -/

