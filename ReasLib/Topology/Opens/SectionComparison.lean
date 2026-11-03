/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.Over
public import ReasLib.Topology.Opens.Subspace

/-!
# Section comparison for sheaves on open subspaces

This module provides canonical isomorphisms between sections of a sheaf pulled back to an open
subspace and sections of the original sheaf on the corresponding ambient open.

The main constructions:
- `sectionIso`: pulling back a sheaf on `X` to `U` and evaluating on `W ≤ U` ≅ evaluating on `W`
- `pullbackSectionIso`: the same for the categorical pullback (requiring concrete-category hypotheses)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace Topology
open TopologicalSpace.Opens TopCat.Opens.Subspace

noncomputable section

universe w v u

namespace TopCat.Opens.Subspace.Section

variable {X : TopCat.{w}}

end TopCat.Opens.Subspace.Section

section Pullback

variable {X : TopCat.{w}}
variable {C : Type u} [Category.{w} C]
variable {FC : C → C → Type v} {CC : C → Type w}
variable [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{w} C FC]
variable [HasColimits C] [HasLimits C]
variable [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]

open TopCat.Opens.Subspace.Section

end Pullback

end

end
