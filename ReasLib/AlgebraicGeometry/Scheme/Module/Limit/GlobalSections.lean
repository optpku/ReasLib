/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Order.Directed
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections.Composition

/-!
# Global sections of pullback modules along limits

This leaf constructs the over-category diagram of global sections obtained by
pulling a module back along a diagram of schemes, together with its canonical
comparison cocone at a cone point. The construction is independent of the
filtered-limit hypotheses used to prove that the comparison map is invertible.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {C : Type u} [Category C]
variable (D : C ⥤ Scheme.{u})

/-- An over-category morphism identifies global sections after its iterated pullback with global
sections after the direct pullback. -/
theorem overPullbackModuleGlobalSections_eq
    (i₀ : C) (ℱ₀ : (D.obj i₀).Modules)
    {A B : Over i₀} (φ : A ⟶ B) :
    globalSections ((pullback (D.map (φ.left ≫ B.hom))).obj ℱ₀) =
      globalSections ((pullback (D.map A.hom)).obj ℱ₀) := by
  rw [Over.w φ]

/-- Functoriality of `D` identifies the two maps used to form an iterated pullback of a module. -/
theorem overPullbackModuleGlobalSections_eq_map_comp
    (i₀ : C) (ℱ₀ : (D.obj i₀).Modules)
    {A B : Over i₀} (φ : A ⟶ B) :
    globalSections ((pullback (D.map φ.left ≫ D.map B.hom)).obj ℱ₀) =
      globalSections ((pullback (D.map (φ.left ≫ B.hom))).obj ℱ₀) := by
  rw [D.map_comp]

/-- The transition map on global sections of pullback modules along a morphism in `Over i₀`. -/
noncomputable def overPullbackModuleGlobalSectionsMap
    (i₀ : C) (ℱ₀ : (D.obj i₀).Modules)
    {A B : Over i₀} (φ : A ⟶ B) :
    globalSections ((pullback (D.map B.hom)).obj ℱ₀) ⟶
      globalSections ((pullback (D.map A.hom)).obj ℱ₀) :=
  let h := (overPullbackModuleGlobalSections_eq_map_comp D i₀ ℱ₀ φ).trans
    (overPullbackModuleGlobalSections_eq D i₀ ℱ₀ φ)
  globalSectionsPullbackComp (D.map φ.left) (D.map B.hom) ℱ₀ ≫ eqToHom h

/-- Pullback to a cone point through an object of `Over i₀` agrees with direct pullback along the
cone leg at `i₀`. -/
theorem limitPullbackModuleGlobalSections_eq
    (c : Cone D) (i₀ : C) (ℱ₀ : (D.obj i₀).Modules) (A : Over i₀) :
    globalSections ((pullback (c.π.app A.left ≫ D.map A.hom)).obj ℱ₀) =
      globalSections ((pullback (c.π.app i₀)).obj ℱ₀) := by
  exact congrArg (fun f : c.pt ⟶ D.obj i₀ ↦ globalSections ((pullback f).obj ℱ₀))
    (c.w A.hom)

/-- The map from stagewise pullback-module global sections to the pullback-module global sections
at a chosen cone point. -/
noncomputable def pullbackModuleGlobalSectionsToLimitMap
    (c : Cone D) (i₀ : C) (ℱ₀ : (D.obj i₀).Modules) (A : Over i₀) :
    globalSections ((pullback (D.map A.hom)).obj ℱ₀) ⟶
      globalSections ((pullback (c.π.app i₀)).obj ℱ₀) :=
  let h := limitPullbackModuleGlobalSections_eq D c i₀ ℱ₀ A
  globalSectionsPullbackComp (c.π.app A.left) (D.map A.hom) ℱ₀ ≫ eqToHom h

end AlgebraicGeometry.Scheme.Modules
