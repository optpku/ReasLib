/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization

/-! # Realization of group schemes as group algebraic spaces -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.GroupScheme

variable {S : Scheme.{u}}

open AlgebraicSpace.SchemeRealization

-- Evaluate the realization on scheme-valued points to use the original group laws.
private theorem realization_toBase_unique {X : AlgebraicSpace S}
    (f g : X ⟶ AlgebraicSpace.ofOver (Over.mk (𝟙 S))) : f = g := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  exact Over.mkIdTerminal.hom_ext _ _

private theorem realization_point_eq {U : Over S} {T : (Over S)ᵒᵖ}
    (p : (AlgebraicSpace.ofOver U).functorOfPoints.obj T) : ofOverPoint p = p :=
  yonedaEquiv.apply_symm_apply p

private theorem realization_point_ext {U : Over S} {T : (Over S)ᵒᵖ}
    {p q : (AlgebraicSpace.ofOver U).functorOfPoints.obj T}
    (h : ofOverPoint p = ofOverPoint q) : p = q :=
  (realization_point_eq p).symm.trans (h.trans (realization_point_eq q))

private theorem realization_one_app (G : GroupScheme S) {T : (Over S)ᵒᵖ}
    (p : T.unop ⟶ Over.mk (𝟙 S)) :
    (AlgebraicSpace.ofOverMap η[G.X]).app T p = (1 : T.unop ⟶ G.X) := by
  change p ≫ η[G.X] = toUnit T.unop ≫ η[G.X]
  congr 1
  exact toUnit_unique _ _

private theorem realization_inv_point (G : GroupScheme S) {T : (Over S)ᵒᵖ}
    (p : (AlgebraicSpace.ofOver G.X).functorOfPoints.obj T) :
    ofOverPoint ((AlgebraicSpace.ofOverMap ι[G.X]).app T p) = (ofOverPoint p)⁻¹ := by
  rw [realization_point_eq, realization_point_eq]
  rfl

end AlgebraicGeometry.GroupScheme
