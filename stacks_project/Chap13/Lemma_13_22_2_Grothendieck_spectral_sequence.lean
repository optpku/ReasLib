/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck
import StacksCheckRecall.CommandCrossRef

@[expose] public section

/-!
# Lemma 13.22.2

The Grothendieck spectral sequence is owned by the neutral ReasLib API.  Its realization keeps
the associated filtered complex, page-two comparison, abutment comparison, boundedness, finite
filtrations, and convergence separately accessible; the map layer records naturality.
-/

open CategoryTheory

/- Lemma 13.22.2 (Grothendieck spectral sequence): for left-exact functors
`A ⥤ B ⥤ C` between abelian categories with enough injectives in `A` and `B`, if `F`
sends injective objects to bounded-below right-acyclic objects for `G`, every `X : D⁺(A)` admits
a bounded convergent spectral sequence with
page-two terms `pageTwo G (Bounded.functor F) X p q`, and degree-`n` abutment
`abutment (Bounded.functor (F ⋙ G)) X n`. -/

/- The canonical specialization uses the total bounded-below right-derived functors of `F` and
`F ⋙ G`. -/

/- The page-two and abutment target objects are reusable independently of a chosen realization. -/
#check @Functor.RightDerived.Grothendieck.pageTwoFunctor
#check @Functor.RightDerived.Grothendieck.pageTwo
#check @Functor.RightDerived.Grothendieck.abutmentFunctor
#check @Functor.RightDerived.Grothendieck.abutment

/- A realization exposes the chosen filtered-complex association and each convergence property. -/

/- The functorial existence theorem and equation-form naturality API support downstream maps. -/

