/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Adjunctions assembled from indexed families

An indexed family of adjunctions `L i ⊣ R i` assembles into an adjunction whose left
adjoint records all `L i` and whose right adjoint takes the product of all `R i`.  The unit,
counit, and Hom equivalence are exposed coordinatewise for use by constructions such as
Godement resolutions.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

variable {I : Type w}
variable {C : Type u₁} [Category.{v₁} C]
variable {D : I → Type u₂} [∀ i, Category.{v₂} (D i)]
variable (L : ∀ i, C ⥤ D i) (R : ∀ i, D i ⥤ C)
variable (adj : ∀ i, L i ⊣ R i) [HasProductsOfShape I C]

namespace Pi

/-- The component of the unit obtained by lifting the units of all the indexed adjunctions to
their product. -/
noncomputable def unitApp (X : C) :
    X ⟶
      (Functor.pi' L ⋙ (Functor.pi R ⋙ Limits.Pi.functor I)).obj X :=
  Limits.Pi.lift (fun i ↦ (adj i).unit.app X)

/-- The component of the counit.  At coordinate `i`, first project the product of the `R j`,
apply `L i`, and then apply the counit of `adj i`. -/
noncomputable def counitApp (Y : ∀ i, D i) :
    ((Functor.pi R ⋙ Limits.Pi.functor I) ⋙ Functor.pi' L).obj Y ⟶ Y :=
  fun i ↦
    (L i).map (Limits.Pi.π (fun j ↦ (R j).obj (Y j)) i) ≫
      (adj i).counit.app (Y i)

end Pi

namespace Pi

end Pi

end CategoryTheory.Adjunction
