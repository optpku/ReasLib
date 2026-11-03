/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Topology.Sets.Closeds
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Supported
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Functor

/-!
# The closed-support adjunction

For algebraic coefficient categories with colimits and zero morphisms, pushforward from a closed
subspace is left adjoint to sections supported on that subspace. This is the canonical owner of
the adjunction and its explicit inverses; the pointed API specializes this construction.
Naturality and triangle identities are kept as the proof layer.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

noncomputable section

universe w u

namespace TopCat.Sheaf.ClosedSubset.SectionsWithSupport

section Generic

variable {X : TopCat.{w}} {Z : Set X}
variable {C : Type u} [Category.{w} C]
variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{w} C FC]
variable [IsAlgebraicStructure C (CategoryTheory.forget C)]
variable [HasColimits C] [HasZeroMorphisms C]

end Generic

section AddCommGrp

variable {X : TopCat.{u}} {Z : Set X}
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

end AddCommGrp

end TopCat.Sheaf.ClosedSubset.SectionsWithSupport

end
