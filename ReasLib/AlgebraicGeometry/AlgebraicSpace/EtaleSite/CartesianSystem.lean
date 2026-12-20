/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback.Cocone

/-!
# Cartesian spaces-étale systems

An object of the 2-limit `lim_i X_{i,spaces,étale}` is a family of étale morphisms
`U_i ⟶ X_i` of algebraic spaces whose transition squares are cartesian. Pullback from
`spacesEtaleSite X` along a cocone `(X, X_i ⟶ X)` sends `U` to `U_i = X_i ×_X U`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace

/-- A cartesian spaces-étale system over a diagram `D : J ⥤ Over B` is a family of étale
morphisms `U_i ⟶ X_i` of algebraic spaces such that every transition square is cartesian. -/
structure CartesianSpacesEtaleSystem.{u, v} {J : Type v} [Category.{v} J] {S : Scheme.{u}}
    {B : AlgebraicSpace S} (D : J ⥤ Over B) where
  /-- The diagram of algebraic spaces `i ↦ U_i`. -/
  functor : J ⥤ AlgebraicSpace S
  /-- The natural family of morphisms `U_i ⟶ X_i`. -/
  π : functor ⟶ D ⋙ Over.forget B
  /-- Each morphism `U_i ⟶ X_i` is étale. -/
  etale : ∀ i, Etale (π.app i)
  /-- Each transition square is a pullback. -/
  isPullback : ∀ {i j : J} (hij : i ⟶ j),
    IsPullback (functor.map hij) (π.app i) (π.app j) (D.map hij).left

universe u v

variable {J : Type v} [Category.{v} J] {S : Scheme.{u}} {B : AlgebraicSpace S}
variable {D : J ⥤ Over B}

/-- A cartesian spaces-étale system is pointwise étale, and every transition square is
cartesian. -/
theorem CartesianSpacesEtaleSystem.spec (U : CartesianSpacesEtaleSystem D) :
    (∀ i, Etale (U.π.app i)) ∧
      ∀ {i j : J} (hij : i ⟶ j),
        IsPullback (U.functor.map hij) (U.π.app i) (U.π.app j) (D.map hij).left :=
  ⟨U.etale, fun hij ↦ U.isPullback hij⟩

/-- A morphism of cartesian spaces-étale systems over `D` is a natural transformation of the
`U_i` commuting with the projections to the `X_i`. -/
structure CartesianSpacesEtaleSystem.Hom (U V : CartesianSpacesEtaleSystem D) where
  /-- The underlying natural transformation `U_i ⟶ V_i`. -/
  nat : U.functor ⟶ V.functor
  /-- Each component is a morphism over `X_i`. -/
  w : ∀ i, nat.app i ≫ V.π.app i = U.π.app i

/-- The identity morphism of a cartesian spaces-étale system. -/
def CartesianSpacesEtaleSystem.Hom.id (U : CartesianSpacesEtaleSystem D) :
    CartesianSpacesEtaleSystem.Hom U U where
  nat := 𝟙 U.functor
  w _ := Category.id_comp _

/-- Composition of compatible natural transformations of cartesian spaces-étale systems. -/
def CartesianSpacesEtaleSystem.Hom.comp {U V W : CartesianSpacesEtaleSystem D}
    (f : CartesianSpacesEtaleSystem.Hom U V) (g : CartesianSpacesEtaleSystem.Hom V W) :
    CartesianSpacesEtaleSystem.Hom U W where
  nat := f.nat ≫ g.nat
  w i := by
    change (f.nat.app i ≫ g.nat.app i) ≫ W.π.app i = U.π.app i
    rw [Category.assoc, g.w, f.w]

end AlgebraicGeometry.AlgebraicSpace
