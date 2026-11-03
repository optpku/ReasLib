/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Equivalence.Pseudofunctor.Mapping
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.Action.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.Comparison.Identity.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.Comparison.Composition.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.Pseudofunctor.Construction

import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for pseudo-comma relative inertia

This leaf identifies the object, square, `2`-cell, local hom, identity
comparison, and composition comparison fields of the relative-inertia
pseudofunctor with their reusable lower-level owners.
-/

@[expose] public section

universe u v u₁ v₁

namespace CategoryTheory
namespace BasedCategory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace RelativeInertia
namespace pseudoComma

noncomputable section

end

end pseudoComma
end RelativeInertia
end BasedCategory
end CategoryTheory
