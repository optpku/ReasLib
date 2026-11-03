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
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Monomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic

/-!
# The diagonal square of a monomorphism of algebraic stacks

For morphisms of algebraic stacks `X ⟶ X' ⟶ Y`, if `X ⟶ X'` is a
monomorphism then the canonical square of relative diagonals over the
induced map of self 2-fibre products is a 2-fibre-product square.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Bicategory
open FiberedCategoryOver.Groupoids
open scoped Bicategory Pseudofunctor.StrongTrans

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

namespace Mono

namespace diagonalSquare

variable {S : Scheme.{u}} {X X' Y : GroupoidsOver S}

/-- The cone over `g, g` with apex `X` and both legs equal to `f`. -/
def commonCone (f : X ⟶ X') (g : X' ⟶ Y) : PseudoPullbackCone g g where
  pt := X
  fst := f
  snd := f
  iso := Iso.refl (f ≫ g)

section

-- The public comparisons expose their concrete private vertexwise implementations.
set_option backward.privateInPublic true

end

end diagonalSquare

end Mono

end AlgebraicGeometry.Groupoids.Hom
