/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Sheaves.Stalks

/-!
# Generic and spatial fibers in the cofinite topology

For the natural numbers with the cofinite topology, the generic fiber functor on opens
assigns a singleton to each nonempty open and the empty type to the empty open. The
spatial stalk functor at a point sends a sheaf of types to the stalk of its underlying
presheaf at that point.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits GrothendieckTopology TopCat TopologicalSpace

noncomputable section

namespace CofiniteTopology.GenericStalk

/-- The natural numbers equipped with the cofinite topology, as a bundled space. -/
abbrev space : TopCat.{0} := TopCat.of (CofiniteTopology ℕ)

/-- The generic fiber sends each nonempty open to a singleton and the empty open to
the empty type, with maps induced by inclusions of opens. -/
def fiber : Opens space ⥤ Type where
  obj U := ULift (PLift (Nonempty U))
  map f := ↾fun h ↦ ⟨⟨Nonempty.map (Set.inclusion (leOfHom f)) h.down.down⟩⟩
  map_id _ := ConcreteCategory.hom_ext _ _ (fun _ ↦ Subsingleton.elim _ _)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ (fun _ ↦ Subsingleton.elim _ _)

/-- The spatial stalk functor sends a sheaf to the stalk of its underlying presheaf
at the given point of the infinite cofinite space. -/
abbrev spatialStalkFunctor (x : space) : space.Sheaf Type ⥤ Type :=
  Sheaf.forget Type space ⋙ Presheaf.stalkFunctor Type x

end CofiniteTopology.GenericStalk

end

end
