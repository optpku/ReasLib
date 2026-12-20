/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Topology.Presheaf.Cech.Coordinates
public import ReasLib.AlgebraicTopology.Cech.OrderedIndex
import Mathlib.Tactic.CrossRefAttribute

/-! @stack 01FI -/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped BigOperators

noncomputable section

universe u v

namespace TopCat.Presheaf.Cech.Ordered

variable {X : TopCat.{u}} {ι : Type v} [LinearOrder ι]

/-- The degree-`p` term of the ordered Cech complex. -/
@[stacks 01FI "ordered Cech term"]
abbrev term (𝒰 : ι → Opens X) (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) :
    AddCommGrpCat.{max u v} :=
  AddCommGrpCat.of
    ((σ : OrderedCechIndex ι p) →
      F.obj (op (TopCat.Presheaf.Cech.intersection 𝒰 σ)))

/-- The function underlying the `j`th ordered Cech coface map. -/
def cofaceToFun (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) (j : Fin (p + 2)) :
    term 𝒰 F p → term 𝒰 F (p + 1) :=
  fun s σ ↦ TopCat.Presheaf.Cech.restriction 𝒰 F σ j (s (σ.delete j))

/-- The function induced degreewise by a morphism of coefficient presheaves. -/
def mapToFun (𝒰 : ι → Opens X)
    {F G : X.Presheaf AddCommGrpCat.{max u v}} (f : F ⟶ G) (p : ℕ) :
    term 𝒰 F p → term 𝒰 G p :=
  fun s σ ↦ f.app (op (TopCat.Presheaf.Cech.intersection 𝒰 σ)) (s σ)

section ExplicitOrder

omit [LinearOrder ι]

variable (o : LinearOrder ι)

end ExplicitOrder

end TopCat.Presheaf.Cech.Ordered

end
