/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Morphism.PageRepresentatives

/-!
# Explicit Limit Representatives of Filtered Morphisms

This module separates the data of eventual cycle and boundary representatives from the
complete-lattice construction of their canonical choices.  It is therefore available to any
downstream convergence argument that supplies extremal representatives explicitly.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory
namespace DecreasingFilteredObject.Hom

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : DecreasingFilteredObject C}

/-- Explicit eventual boundary and cycle representatives of a filtered morphism, together with
their universal extremal properties.  Cycles live in the source and boundaries live in the
target, so this owner applies to arbitrary filtered morphisms rather than only endomorphisms. -/
@[stacks 012I "explicit limit representatives of a filtered morphism"]
structure LimitRepresentatives (f : X ⟶ Y) where
  /-- The eventual boundary representative at a filtration index. -/
  boundary : ℤ → Subobject Y.obj
  /-- The eventual cycle representative at a filtration index. -/
  cycle : ℤ → Subobject X.obj
  /-- The eventual boundary is the least upper bound of all finite boundary representatives. -/
  boundary_isLUB (p : ℤ) :
    IsLUB (Set.range fun r : ℕ ↦ f.boundaryRepresentative r p) (boundary p)
  /-- The eventual cycle is the greatest lower bound of all finite cycle representatives. -/
  cycle_isGLB (p : ℤ) :
    IsGLB (Set.range fun r : ℕ ↦ f.cycleRepresentative r p) (cycle p)

namespace LimitRepresentatives

variable {f : X ⟶ Y}

section Canonical

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

end Canonical

end LimitRepresentatives

end DecreasingFilteredObject.Hom
end CategoryTheory
