/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic

/-!
# Spaces of sections

Sections of an algebraic-space morphism over a scheme form a contravariant functor.
For an étale morphism onto a finite locally free scheme, this functor is an algebraic
space étale over the base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SpaceOfSections

variable {U Z : Scheme.{u}} {W : AlgebraicSpace U}

/-- The fibre product `Z ×_U T`, viewed as a scheme over `U`. -/
def zOver (π : Z ⟶ U) (T : Over U) : Over U :=
  Over.mk (pullback.fst π T.hom ≫ π)

/-- The projection `Z ×_U T ⟶ Z` over `U`. -/
def zProj (π : Z ⟶ U) (T : Over U) : zOver π T ⟶ Over.mk π :=
  Over.homMk (pullback.fst π T.hom) rfl

/-- The scheme morphism `Z ×_U T' ⟶ Z ×_U T` induced by `h : T' ⟶ T`. -/
def zOverMap_left (π : Z ⟶ U) {T T' : Over U} (h : T' ⟶ T) :
    pullback π T'.hom ⟶ pullback π T.hom :=
  pullback.map π T'.hom π T.hom (𝟙 Z) h.left (𝟙 U)
    ((Category.comp_id π).trans (Category.id_comp π).symm)
    ((Category.comp_id T'.hom).trans (Over.w h).symm)

/-- A section of `W_T ⟶ Z_T`, encoded by a point of `W` over `Z_T` whose represented
morphism lies over `Z`. -/
structure Point (π : Z ⟶ U) (f : W ⟶ ofOver (Over.mk π)) (T : Over U) : Type u where
  /-- The functor-of-points element corresponding to the morphism `Z_T ⟶ W`. -/
  value : W.functorOfPoints.obj (op (zOver π T))
  /-- The represented morphism is a section over `Z`. -/
  is_section : (yonedaEquiv.symm value : ofOver (zOver π T) ⟶ W) ≫ f =
    SchemeRealization.ofOverMap (zProj π T)

/-- The morphism `Z_T ⟶ W` represented by a section. -/
def Point.σ {π : Z ⟶ U} {f : W ⟶ ofOver (Over.mk π)} {T : Over U}
    (p : Point π f T) : ofOver (zOver π T) ⟶ W :=
  yonedaEquiv.symm p.value

/-- Construct a section from a morphism `Z_T ⟶ W` over `Z`. -/
def Point.of {π : Z ⟶ U} {f : W ⟶ ofOver (Over.mk π)} {T : Over U}
    (σ : ofOver (zOver π T) ⟶ W)
    (h : σ ≫ f = SchemeRealization.ofOverMap (zProj π T)) : Point π f T where
  value := yonedaEquiv (σ : yoneda.obj (zOver π T) ⟶ W.functorOfPoints)
  is_section := by
    have hσ := (yonedaEquiv (X := zOver π T) (F := W.functorOfPoints)).symm_apply_apply
      (σ : yoneda.obj (zOver π T) ⟶ W.functorOfPoints)
    exact (congrArg (fun τ : ofOver (zOver π T) ⟶ W => τ ≫ f) hσ).trans h

/-- The morphism represented by a section lies over `Z`. -/
theorem Point.spec {π : Z ⟶ U} {f : W ⟶ ofOver (Over.mk π)} {T : Over U}
    (p : Point π f T) : p.σ ≫ f = SchemeRealization.ofOverMap (zProj π T) :=
  p.is_section

/-- The functor-of-points element underlying a section. -/
def Point.asHom {π : Z ⟶ U} {f : W ⟶ ofOver (Over.mk π)} {T : Over U}
    (p : Point π f T) : W.functorOfPoints.obj (op (zOver π T)) :=
  p.value

end AlgebraicGeometry.AlgebraicSpace.SpaceOfSections
