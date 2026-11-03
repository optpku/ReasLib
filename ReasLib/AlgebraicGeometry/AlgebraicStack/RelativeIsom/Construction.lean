/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Lift
public import ReasLib.CategoryTheory.Fibered.Groupoids.Base
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Functoriality.Map.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicStack.RelativeIsom.Automorphisms
public import ReasLib.AlgebraicGeometry.GroupoidsOver.BaseProjection

/-!
# Relative isomorphism sheaves

For morphisms `x1, x2 : Z ⟶ X` and a 2-morphism `α : f ∘ x1 ⟶ f ∘ x2`, the
relative sheaf of isomorphisms from `x1` to `x2` is the 2-fibre product of
`Z ×_X Z ⟶ Z ×_Y Z` against the diagonal `Δ^α : Z ⟶ Z ×_Y Z`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Bicategory
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.RelativeIsom

end AlgebraicGeometry.AlgebraicStack.RelativeIsom
