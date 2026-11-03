/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ChangeOfSite.FullyFaithful
import StacksCheckRecall

/-!
# Lemma 94.18.2

Enlarging the chosen big fppf site induces a locally equivalent pseudofunctor
on algebraic stacks. Its essential image is characterized by smooth
presentations whose object and arrow spaces descend to the smaller site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ChosenBigFppfSite
open scoped CategoryTheory.Bicategory

universe u v w

/- Lemma 94.18.2 (1): inverse image defines a functor of 2-categories
of algebraic stacks over S and an equivalence on every morphism category. -/

/- Lemma 94.18.2 (2): an algebraic stack on the larger site is equivalent
to an inverse image if and only if it has a smooth presentation [U'/R']
with U' and R' isomorphic to inverse images of smaller-site algebraic spaces. -/

