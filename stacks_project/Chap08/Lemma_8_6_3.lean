/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids.FiberIsoClassPresheaf.Criterion
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids.AssociatedSets.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids.AssociatedSets.Comparison
import StacksCheckRecall

@[expose] public section

namespace CategoryTheory

/- Lemma 8.6.3: a category fibered in setoids is a stack exactly when its presheaf of fiberwise
isomorphism classes is a sheaf. -/

/- The associated-sets construction is functorial on the homotopy category and therefore defines
a pseudofunctor from setoid stacks to the locally discrete bicategory of set stacks. -/

/- Represented-morphism compatibility remains available for consumers working directly in the
setoid-stack bicategory. -/

/- The source-facing stack predicate reduces to the ordinary stack condition once the setoid
fiber structure is fixed. -/

end CategoryTheory
