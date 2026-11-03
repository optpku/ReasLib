/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.StrongTrans
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.Computations.Setoids
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.StrongTrans.Groupoids

/-!
# Strong inertia transformations on stacks in setoids

The setoid-stack transformations are obtained by restricting the groupoid-stack
transformations through the thin-fibre property.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Setoids.Inertia

variable (J : GrothendieckTopology C)

namespace forget.strongTrans

end forget.strongTrans

namespace identitySection.strongTrans

end identitySection.strongTrans

end StackOver.Setoids.Inertia

end CategoryTheory
