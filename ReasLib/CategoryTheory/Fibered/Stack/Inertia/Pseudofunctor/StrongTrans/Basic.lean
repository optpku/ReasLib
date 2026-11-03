/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.StrongTrans
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Stable.StrongTrans
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.Computations.Basic

/-!
# Strong inertia transformations on stacks

The forgetful morphism and identity-automorphism section, assembled as strong transformations
of the absolute-inertia pseudofunctor on stacks.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Inertia

variable (J : GrothendieckTopology C)

namespace forget.strongTrans

end forget.strongTrans

namespace identitySection.strongTrans

end identitySection.strongTrans

end StackOver.Inertia

end CategoryTheory
