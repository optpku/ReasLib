/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.Topology.Category.FinTopCat

/-!
# Continuous actions on discrete finite sets

The topology on `FintypeCat` supplied by `FintypeCatDiscrete` is discrete.
Consequently every continuous action of a topological monoid on an object of
`FintypeCat` belongs to the discrete full subcategory.
The equivalence `finiteDiscreteEquivalence` equips each action with this
discreteness proof, and its inverse forgets that proof.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

open CategoryTheory
open scoped FintypeCatDiscrete

noncomputable section
universe u v

namespace CategoryTheory.ContAction

/-- Finite continuous actions already carry the discrete topology. -/
def finiteDiscreteEquivalence (G : Type v) [Monoid G] [TopologicalSpace G] :
    ContAction FintypeCat.{u} G ≌ DiscreteContAction FintypeCat.{u} G where
  functor :=
    { obj := fun X ↦ ⟨X, by change DiscreteTopology X.obj.V; infer_instance⟩
      map := fun f ↦ ObjectProperty.homMk f }
  inverse := forget₂ _ _
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X)
  counitIso := NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ (Iso.refl X.obj))

end CategoryTheory.ContAction

end
