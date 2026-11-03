/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.ExtensionByInitial.Basic
public import ReasLib.Topology.Sheaf.Pushforward
public import ReasLib.Topology.Presheaf.ExtensionByInitial.Properties
public import ReasLib.Topology.Sheaves.Pullback.Forget
public import ReasLib.Topology.Sheaves.Stalks.Pullback
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.Topology.Sheaves.AddCommGrpCat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Properties of extension by an initial object

This module is the canonical sheaf-level API for extension by an initial object along an open
subspace inclusion. The construction itself is owned by
`TopCat.Presheaf.ExtensionByInitial` and `TopCat.Sheaf.ExtensionByInitial`; the generic
presheaf adjunction lives in `TopCat.Presheaf.ExtensionByInitial.Properties`. This file owns the
sheaf adjunction, stalk, essential-image, and coefficient-category-specialized properties.

The sheaf API is organized under the construction namespaces:

- `TopCat.Sheaf.ExtensionByInitial.Properties` for the sheaf adjunction and stalks;
- `TopCat.Sheaf.ExtensionByInitial.Type` and `.AddCommGrp` for common coefficients.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open CategoryTheory.Limits
open TopCat.Opens.Subspace

noncomputable section

universe w v u

section Sheaf

variable {X : TopCat.{w}}
variable {C : Type u} [Category.{w} C] [HasInitial C] [HasColimits C]
variable [HasLimits C]
variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{w} C FC]
variable [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]
variable [HasWeakSheafify (Opens.grothendieckTopology X) C]

namespace TopCat.Sheaf.ExtensionByInitial.Properties

end TopCat.Sheaf.ExtensionByInitial.Properties

namespace TopCat.Sheaf.ExtensionByInitial.Type

variable {X : TopCat.{w}}

end TopCat.Sheaf.ExtensionByInitial.Type

namespace TopCat.Sheaf.ExtensionByInitial.AddCommGrp

variable {X : TopCat.{w}}

end TopCat.Sheaf.ExtensionByInitial.AddCommGrp

end Sheaf

namespace TopCat.Sheaf.ExtensionByInitial.OpenEmbedding

variable {X U : TopCat.{w}} {j : U ⟶ X}

section Construction

variable {C : Type u} [Category.{v} C] [HasInitial C]
variable [HasWeakSheafify (Opens.grothendieckTopology X) C]

end Construction

section Properties

variable {C : Type u} [Category.{w} C] [HasInitial C] [HasColimits C] [HasLimits C]
variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{w} C FC]
variable [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]
variable [HasWeakSheafify (Opens.grothendieckTopology X) C]

end Properties

end TopCat.Sheaf.ExtensionByInitial.OpenEmbedding

end

end
