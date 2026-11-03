/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Computations
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Lift
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Functoriality.Map.Projections
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Thickening.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicStack.TwoFibreProduct.Bicategory

/-!
# The induced self 2-fibre-product map of a morphism of thickenings

A morphism of thickenings of algebraic stacks induces a thickening of the
chosen self 2-fibre products, and the canonical square of relative diagonals
is a 2-fibre-product square.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsThickening.diagonalSquare

variable {S : Scheme.{u}} {X X' Y Y' : GroupoidsOver S}
variable {i : X ⟶ X'} {j : Y ⟶ Y'}
variable {f : X ⟶ Y} {f' : X' ⟶ Y'}

section DiagonalComparison

-- The public comparison is assembled from private universal-lift presentations.
-- This scoped module-visibility setting preserves that implementation boundary.
set_option backward.privateInPublic true

namespace Implementation

/-- The cone over `f', f'` with apex `X` and both legs equal to `i`. -/
private abbrev commonCone (i : X ⟶ X') (f' : X' ⟶ Y') : PseudoPullbackCone f' f' where
  pt := X
  fst := i
  snd := i
  iso := Iso.refl (i ≫ f')

end Implementation

end DiagonalComparison

end AlgebraicGeometry.AlgebraicStack.IsThickening.diagonalSquare

namespace AlgebraicGeometry.AlgebraicStack.IsThickening.Hom

variable {S : Scheme.{u}} {X X' Y Y' : GroupoidsOver S}

variable {i : X ⟶ X'} {j : Y ⟶ Y'}  
variable {f : X ⟶ Y} {f' : X' ⟶ Y'}

end AlgebraicGeometry.AlgebraicStack.IsThickening.Hom
