/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic
import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived
import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived
import StacksCheckRecall

@[expose] public section

/-!
# Derived functors and acyclic objects

The reusable API models acyclicity by the statement that the degree-zero complex computes the
appropriate derived functor.  Bounded and unbounded variants are distinguished by namespaces,
not by repeating the ambient construction in one declaration name.
-/

open CategoryTheory ComplexShape

/-
Definition 13.15.3 (0157): right and left derived functors are the corresponding partial derived
functors, and an object is acyclic when its degree-zero complex computes that derived functor.
-/

@[stacks 0157] #check @Functor.RightDerived.Bounded.functor
#check @Functor.RightDerived.Bounded.unit

#check @Functor.RightDerived.Bounded.map

#check @Functor.RightDerived.Bounded.degree.map

#check @Functor.RightDerived.degree.modelFunctor
#check @Functor.RightDerived.degree.fromHomotopy.modelFunctor

#check @Functor.RightDerived.Bounded.fromCochainMap

#check @Functor.RightAcyclic.Bounded
#check @Functor.RightAcyclic.Bounded.Termwise
#check @Functor.RightAcyclic
#check @Functor.RightAcyclic.Termwise

#check @Functor.LeftAcyclic
#check @Functor.LeftAcyclic.Termwise
#check @HomotopyCategory.Plus.singleFunctor

