/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Covering simplices of a 1-morphism of categories fibred in groupoids

The category `U_n` attached to a 1-morphism `f : U ⟶ X` of categories fibred in
groupoids, with projection `f_n : U_n ⟶ X` and strictly functorial operators `U_φ`.
-/

@[expose] public section

open CategoryTheory
open scoped Bicategory Simplicial

noncomputable section

universe u v w vS

namespace CategoryTheory.FiberedCategoryOver.Groupoids.Cech

variable {C : Type u} [Category.{v} C]
variable {U X : FiberedCategoryOver.Groupoids C}

namespace Simplex

/-- Covering simplices are the categorical pullback of componentwise application
of the covering morphism and the diagonal on its target. -/
abbrev Obj (f : U ⟶ X) (n : SimplexCategory) :=
  Limits.CategoricalPullback
    (Functor.pi (fun _ : Fin (n.len + 1) ↦ toFunctor f))
    (Functor.pi' (fun _ : Fin (n.len + 1) ↦ Functor.id X.total))

/-- The vertices of a covering simplex. -/
def Obj.vertices {f : U ⟶ X} {n : SimplexCategory} (P : Obj f n) :
    Fin (n.len + 1) → U.total := P.fst

/-- The common apex of a covering simplex. -/
def Obj.apex {f : U ⟶ X} {n : SimplexCategory} (P : Obj f n) : X.total := P.snd

/-- The component structure isomorphisms of a covering simplex. -/
def Obj.iso {f : U ⟶ X} {n : SimplexCategory} (P : Obj f n)
    (i : Fin (n.len + 1)) : (toFunctor f).obj (P.vertices i) ≅ P.apex :=
  Pi.isoApp (Limits.CategoricalPullback.iso P) i

/-- Morphisms of covering simplices are the inherited categorical-pullback morphisms. -/
abbrev Hom {f : U ⟶ X} {n : SimplexCategory} (P Q : Obj f n) := P ⟶ Q

/-- The component vertex maps of a morphism of covering simplices. -/
def Hom.vertex {f : U ⟶ X} {n : SimplexCategory} {P Q : Obj f n} (φ : Hom P Q) :
    ∀ i : Fin (n.len + 1), P.vertices i ⟶ Q.vertices i := φ.fst

/-- The apex map of a morphism of covering simplices. -/
def Hom.apex {f : U ⟶ X} {n : SimplexCategory} {P Q : Obj f n} (φ : Hom P Q) :
    P.apex ⟶ Q.apex := φ.snd

/-- Vertex and apex maps commute with each component structure isomorphism. -/
theorem Hom.comm {f : U ⟶ X} {n : SimplexCategory} {P Q : Obj f n} (φ : Hom P Q)
    (i : Fin (n.len + 1)) :
    (toFunctor f).map (φ.vertex i) ≫ (Q.iso i).hom = (P.iso i).hom ≫ φ.apex :=
  congrFun φ.w i

/-- Construct a covering simplex from vertices, an apex, and structure isomorphisms. -/
def objMk {f : U ⟶ X} {n : SimplexCategory}
    (vertices : Fin (n.len + 1) → U.total) (apex : X.total)
    (iso : ∀ i : Fin (n.len + 1), (toFunctor f).obj (vertices i) ≅ apex) :
    Obj f n :=
  ⟨vertices, apex, Pi.isoMk iso⟩

/-- Construct a covering-simplex morphism from compatible vertex and apex maps. -/
def homMk {f : U ⟶ X} {n : SimplexCategory} {P Q : Obj f n}
    (vertex : ∀ i : Fin (n.len + 1), P.vertices i ⟶ Q.vertices i)
    (apex : P.apex ⟶ Q.apex)
    (comm : ∀ i : Fin (n.len + 1),
      (toFunctor f).map (vertex i) ≫ (Q.iso i).hom = (P.iso i).hom ≫ apex) :
    Hom P Q :=
  ⟨vertex, apex, funext comm⟩

end Simplex

end CategoryTheory.FiberedCategoryOver.Groupoids.Cech

namespace CategoryTheory.Limits.CategoricalPullback.Hom

export CategoryTheory.FiberedCategoryOver.Groupoids.Cech.Simplex.Hom (vertex apex comm)

end CategoryTheory.Limits.CategoricalPullback.Hom

namespace CategoryTheory.FiberedCategoryOver.Groupoids.Cech

variable {C : Type u} [Category.{v} C]
variable {U X : FiberedCategoryOver.Groupoids C}

/-- The functor sending a covering-simplex object to its apex in `X`. -/
def apexFunctor (f : U ⟶ X) (n : SimplexCategory) : Simplex.Obj f n ⥤ X.total :=
  Limits.CategoricalPullback.π₂ _ _

/-- The projection of `U_n` to the base category `C`, via the apex. -/
def projectionFunctor (f : U ⟶ X) (n : SimplexCategory) : Simplex.Obj f n ⥤ C :=
  apexFunctor f n ⋙ X.p

end CategoryTheory.FiberedCategoryOver.Groupoids.Cech
