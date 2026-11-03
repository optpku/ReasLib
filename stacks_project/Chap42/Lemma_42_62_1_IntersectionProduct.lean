/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.Over

/-!
# Compatibility API for intersection products over a field

The cap action and diagonal comparison square specialize the canonical general-base
constructions. Intersection products are provided by their mathematical owner.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules 

noncomputable section

universe u

namespace AlgebraicGeometry

namespace BivariantClass

end BivariantClass

namespace ChowGroup

variable {k : Type u} [Field k]

/-- The structure morphism of `Y ×_X Z` over `X`. -/
noncomputable def intersectionSquare_fst {X Y Z : SchemeOverField k}
    (fY : Y ⟶ X) (fZ : Z ⟶ X) :
    pullback fY fZ ⟶ X :=
  Dedekind.fiberProductToBase fY fZ

/-- The comparison morphism `Y ×_X Z ⟶ Y ×_k Z`. -/
noncomputable def intersectionSquare_toProduct {X Y Z : SchemeOverField k}
    (fY : Y ⟶ X) (fZ : Z ⟶ X) :
    pullback fY fZ ⟶ Y ⨯ Z :=
  Dedekind.fiberProductToProduct fY fZ

end ChowGroup

end AlgebraicGeometry
