/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.RelativeFunctoriality.Stable.Naturality
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Functoriality.Map.Projections
public import ReasLib.AlgebraicGeometry.AlgebraicStack.RelativeIsom.Group
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Base
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Isom.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicStack.RelativeIsom.Construction

/-!
# Kernel and comparison maps of relative automorphism sheaves

For a morphism `f : X ⟶ Y` of algebraic stacks and a morphism `x : Z ⟶ X`
from an algebraic space, the relative automorphism sheaf sits in a left-exact
sequence of group objects
`Isom_{X/Y}(x, x) ⟶ Isom_X(x, x) ⟶ Isom_Y(f ∘ x, f ∘ x)` in the homotopy
category of algebraic spaces over `Z`. The relative isomorphism sheaf is the
apex of the 2-fibre product of `pairComparison` against `diagonalAlpha`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory AlgebraicGeometry Bicategory
open FiberedCategoryOver.Groupoids
open FiberedCategoryOver.Groupoids.RelativeInertia
open scoped Bicategory CategoryTheory.MonObj Pseudofunctor.StrongTrans

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.RelativeIsom

/-- Parallel vertical transformations into a faithful fibration are equal. -/
private theorem Implementation.twoCell_ext {S : Scheme.{u}} {A W : GroupoidsOver S}
    (hW : W.p.Faithful) {F G : A ⟶ W} (a b : F ⟶ G) : a = b := by
  apply Bicategory.InducedBicategory.hom₂_ext
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext p
  apply hW.map_injective
  rw [IsHomLift.fac' W.p (𝟙 (A.p.obj p)) ((toNatTrans a).app p),
    IsHomLift.fac' W.p (𝟙 (A.p.obj p)) ((toNatTrans b).app p)]

end AlgebraicGeometry.AlgebraicStack.RelativeIsom
