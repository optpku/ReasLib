/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory

/-!
# Factorization of morphisms of categories fibred in groupoids

In the bicategory of categories fibred in groupoids over a scheme `S`,
`AlgebraicGeometry.Groupoids.Hom.FactorsThrough f ι` expresses that a morphism `f : Y ⟶ X`
factors through `ι : Z ⟶ X` up to invertible 2-morphism. It asserts the existence of a
morphism `g : Y ⟶ Z` and a 2-isomorphism from `g ≫ ι` to `f`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.Groupoids.Hom

variable {S : Scheme.{u}}

/-- A morphism factors through another morphism when it is 2-isomorphic to a
composite through that morphism. -/
def FactorsThrough {X Y Z : GroupoidsOver S} (f : Y ⟶ X) (ι : Z ⟶ X) : Prop :=
  ∃ g : Y ⟶ Z, Nonempty (g ≫ ι ≅ f)

end AlgebraicGeometry.Groupoids.Hom
