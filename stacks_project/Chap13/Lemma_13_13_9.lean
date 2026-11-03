/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Filtration.Derived.BoundedLocalization.Triangulated
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.MorphismProperty CategoryTheory.ObjectProperty

universe v u

namespace CategoryTheory.FilteredObject.FiniteDerived

/- Lemma 13.13.9 (`05S6`): the three bounded variants of finite filtered acyclic complexes
and finite filtered quasi-isomorphisms. -/
@[stacks 05S6] #check Plus.Acyclic
@[stacks 05S6] #check Minus.Acyclic
@[stacks 05S6] #check Bounded.Acyclic
@[stacks 05S6] #check Plus.QuasiIso
@[stacks 05S6] #check Minus.QuasiIso
@[stacks 05S6] #check Bounded.QuasiIso

section Closure

variable (C : Type u) [Category.{v} C] [Abelian C]

/- Lemma 13.13.9 (`05S6`): these acyclic properties are strictly full, saturated under
retracts, and triangulated. -/

/- Lemma 13.13.9 (`05S6`): the corresponding quasi-isomorphisms are saturated
multiplicative systems. -/

end Closure

/- Lemma 13.13.9 (`05S6`) (1): the bounded-below quotient has the stated kernel, localizes at
finite filtered quasi-isomorphisms, and is triangulated. -/

/- Lemma 13.13.9 (`05S6`) (2): the bounded-above quotient has the stated kernel, localizes at
finite filtered quasi-isomorphisms, and is triangulated. -/

/- Lemma 13.13.9 (`05S6`) (3): the bounded quotient has the stated kernel, localizes at finite
filtered quasi-isomorphisms, and is triangulated. -/

end CategoryTheory.FilteredObject.FiniteDerived
