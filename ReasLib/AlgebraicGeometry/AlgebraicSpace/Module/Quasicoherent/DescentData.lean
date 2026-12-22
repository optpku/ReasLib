/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import ReasLib.CategoryTheory.Sites.Descent.DescentDataPrime.OfIso
public import ReasLib.CategoryTheory.Limits.ChosenPullback.Canonical
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf

/-!
# Quasi-coherent descent data on algebraic spaces

A family of morphisms of algebraic spaces determines a category of module-sheaf descent data.
Quasi-coherent descent data is the full subcategory on componentwise quasi-coherent objects,
with a chosen-overlap presentation recovering the pairwise comparison isomorphisms and the
cocycle condition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.QCoh

variable {I : Type v} {S : Scheme.{u}} {X : AlgebraicSpace S}
  (Xᵢ : I → AlgebraicSpace S) (f : ∀ i, Xᵢ i ⟶ X)

namespace DescentData

/-- The canonical pairwise fibre product of a family of morphisms of algebraic spaces. -/
noncomputable def overlap (i j : I) : ChosenPullback (f i) (f j) :=
  ChosenPullback.ofHasPullback (f i) (f j)

/-- The canonical triple fibre product of a family of morphisms of algebraic spaces. -/
noncomputable def tripleOverlap (i j k : I) :
    ChosenPullback₃ (overlap Xᵢ f i j) (overlap Xᵢ f j k) (overlap Xᵢ f i k) :=
  let h₁₂ := overlap Xᵢ f i j
  let h₂₃ := overlap Xᵢ f j k
  let h₁₃ := overlap Xᵢ f i k
  let h := ChosenPullback.ofHasPullback h₁₂.p₂ h₂₃.p₁
  ChosenPullback₃.ofMiddle h₁₂ h₂₃ h₁₃ h
    { f := pullback.lift (h.p₁ ≫ h₁₂.p₁) (h.p₂ ≫ h₂₃.p₂) (by
        calc
          (h.p₁ ≫ h₁₂.p₁) ≫ f i = (h.p₁ ≫ h₁₂.p₂) ≫ f j := by
            rw [Category.assoc, h₁₂.condition, ← Category.assoc]
          _ = (h.p₂ ≫ h₂₃.p₁) ≫ f j := by rw [h.condition]
          _ = (h.p₂ ≫ h₂₃.p₂) ≫ f k := by
            rw [Category.assoc, h₂₃.condition, ← Category.assoc])
      f_p₁ := by apply pullback.lift_fst
      f_p₂ := by apply pullback.lift_snd
      f_p := by
        change (pullback.lift _ _ _ ≫ pullback.fst (f i) (f k)) ≫ f i = _
        rw [pullback.lift_fst, Category.assoc]
        rfl }

namespace Chosen

variable (sq : ∀ i j, ChosenPullback (f i) (f j))
variable (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

end Chosen

end DescentData

end AlgebraicGeometry.AlgebraicSpace.QCoh
