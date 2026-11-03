/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.StrongTrans.Lift
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Composition.Identity
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Precomposition.StrongTrans
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.StrongTrans.Forget.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.StrongTrans.IdentitySection.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Object-level strong transformations for cartesian inertia

This file owns the based and fibred object-level transformations used before
the locally induced hom-property lift.  Their component, naturality, and
membership computations are in `...StrongTrans.Computations`.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory.FiberedCategoryOver.Inertia.objectLift

open BasedCategory BasedFunctor
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

end CategoryTheory.FiberedCategoryOver.Inertia.objectLift
