/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Sequential.DerivedLimit
import StacksCheckRecall

/-!
# Lemma 15.88.1: derived inverse limits for sequential varying-ring modules

@stack 091D

The construction and its five independent clauses are owned by
`CategoryTheory.SequentialInverseSystem.ModuleSystem.DerivedLimit`.  This file is the
source-facing recall and keeps the established unqualified names available to older Chapter 15
consumers.
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory

/- Textbook notation for the varying-ring derived inverse-limit object. -/
scoped notation:max "R" " lim(" K ")" =>
  Functor.obj
    (SequentialInverseSystem.ModuleSystem.DerivedLimit.ringedModuleDerivedInverseLimitFunctor
      _ _) K

end CategoryTheory

/- Lemma 15.88.1 (Stacks 091D): the inverse-limit functor on varying-ring module systems has a
total right derived functor. -/

/- Lemma 15.88.1 (1): higher derived inverse limits vanish above degree `1`. -/

/- Lemma 15.88.1 (2): the product-difference complex is expressed canonically by the Milnor
derived-limit presentation of the fixed-base tower. -/

/- Lemma 15.88.1 (3): Mittag-Leffler systems are right acyclic for inverse limit. -/

/- Lemma 15.88.1 (4): every derived object has a termwise inverse-limit-acyclic representative. -/

/- Lemma 15.88.1 (5): a termwise acyclic complex computes the derived inverse limit. -/

