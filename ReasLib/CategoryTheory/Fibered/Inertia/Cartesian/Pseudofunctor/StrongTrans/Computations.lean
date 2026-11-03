/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.StrongTrans.Construction

/-!
# Computations for object-level strong transformations of cartesian inertia

This module exposes the ambient components and naturality isomorphisms of the
canonical forgetful and identity-section lifts.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory.FiberedCategoryOver.Inertia.objectLift

open BasedCategory BasedFunctor
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace forget.strongTrans

end forget.strongTrans

namespace identitySection.strongTrans

end identitySection.strongTrans

end CategoryTheory.FiberedCategoryOver.Inertia.objectLift
