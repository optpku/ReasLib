/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent

/-!
# Descent data for quasi-coherent modules

For a family of scheme morphisms to a common base, pullback of module sheaves defines
the descent data. This module singles out the full subcategory of data whose sheaves
are quasi-coherent on every member of the family. It also provides the presentation
with chosen pairwise and triple fiber products and the transition isomorphisms on
pairwise overlaps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme.Modules

/-- The module-sheaf pseudofunctor on schemes, retaining its pullback functors. -/
noncomputable abbrev descentPseudofunctor :
    Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat :=
  pseudofunctor.comp Bicategory.Adj.forget₁

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.QCoh

open ObjectProperty

variable {I : Type v} {S : Scheme.{u}} (X : I → Scheme.{u}) (f : ∀ i, X i ⟶ S)

/-- The property that every component of canonical module descent data is quasi-coherent. -/
abbrev descentProperty :
    ObjectProperty (Modules.descentPseudofunctor.DescentData f) :=
  fun D ↦ ∀ i, (D.obj i).IsQuasicoherent

/-- Quasi-coherent descent data for the family `f : ∀ i, X i ⟶ S`. -/
abbrev DescentData :=
  (descentProperty X f).FullSubcategory

namespace DescentData

/-- Regard canonical module descent data with quasi-coherent components as quasi-coherent
descent data. -/
def of (D : Modules.descentPseudofunctor.DescentData f)
    (hD : ∀ i, (D.obj i).IsQuasicoherent) : DescentData X f :=
  ⟨D, hD⟩

/-- The property that every component in a chosen-overlap presentation is quasi-coherent. -/
abbrev chosenProperty
    (sq : ∀ i j, ChosenPullback (f i) (f j))
    (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)) :
    ObjectProperty (Modules.descentPseudofunctor.DescentData' sq sq₃) :=
  fun D ↦ ∀ i, (D.obj i).IsQuasicoherent

/-- The chosen pairwise- and triple-overlap presentation of quasi-coherent descent data. -/
abbrev Chosen
    (sq : ∀ i j, ChosenPullback (f i) (f j))
    (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)) :=
  (chosenProperty X f sq sq₃).FullSubcategory

namespace Chosen

variable (sq : ∀ i j, ChosenPullback (f i) (f j))
variable (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

/-- Regard chosen-overlap descent data with quasi-coherent components as a chosen
quasi-coherent descent datum. -/
def of (D : Modules.descentPseudofunctor.DescentData' sq sq₃)
    (hD : ∀ i, (D.obj i).IsQuasicoherent) : Chosen X f sq sq₃ :=
  ⟨D, hD⟩

/-- The source comparison morphism on a chosen pairwise overlap, as an isomorphism. -/
noncomputable def transitionIso (D : Chosen X f sq sq₃) (i j : I) :=
  asIso (D.obj.hom i j)

end Chosen

end DescentData

end AlgebraicGeometry.Scheme.QCoh
