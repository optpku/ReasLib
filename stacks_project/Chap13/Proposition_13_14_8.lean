/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Functor.Derived.Definedness
import StacksCheckRecall

@[expose] public section

/-!
# Triangulated Domains of Definition for Derived Functors

This source entry is a thin bridge to the general pointwise-derived definedness API in ReasLib.
The implementation deliberately exposes no chapter-local localization system, notation, or
instance construction.
-/

namespace CategoryTheory

/- Proposition 13.14.8: for an exact functor in a triangulated localization situation, the
objects where its pointwise right or left derived value is defined form a strictly full
triangulated subcategory.  The induced functor and its restricted localization factorization are
respectively exact and shift-compatible. -/

/- The derived-domain functors and their localization factors are the reusable downstream
construction, rather than source-local `RF`/`LF` notation. -/

@[stacks 05SE] #check @Functor.RightDerived.Definedness.functor

@[stacks 05SE] #check @Functor.LeftDerived.Definedness.functor

@[stacks 05SE] #check @LocalizerMorphism.fullyFaithfulLocalizedFunctor

@[stacks 05SE] #check @NatTrans.shift_app_comm

end CategoryTheory
