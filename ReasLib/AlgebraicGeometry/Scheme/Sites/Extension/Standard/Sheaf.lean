/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Sites.Small
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Conditions

/-!
# Standard-cover sheaf extensions

This leaf translates a finite affine family of arrows in a full subcategory of
`Over S` into a standard-cover test and proves the corresponding sheaf
extension interface. Directed-limit descent of covers belongs to the sibling
`Standard.Descent` leaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ObjectProperty

universe u v

namespace AlgebraicGeometry

noncomputable section

namespace StandardTopology

/-- The Grothendieck topology on `Over S` selected by a standard topology. -/
abbrev overTopology (τ : StandardTopology) (S : Scheme.{u}) :
    GrothendieckTopology (Over S) :=
  match τ with
  | zariski => Scheme.zariskiTopology.over S
  | etale => S.overGrothendieckTopology @Etale
  | smooth => S.overGrothendieckTopology @Smooth
  | syntomic => S.overGrothendieckTopology (@Syntomic)
  | fppf => Scheme.fppfTopology.over S

namespace Affine

/-- The finite affine family induced by a finite family of arrows in a full
subcategory of `Over S`. -/
def coverFamily {S : Scheme.{u}} (C : ObjectProperty (Over S))
    {n : ℕ} {X : C.FullSubcategory} (U : Fin n → C.FullSubcategory)
    (f : ∀ i, U i ⟶ X)
    (hU_affine : ∀ i, IsAffine ((U i).obj : Over S).left) :
    AffineFamilyOver ((X.obj : Over S).left) where
  n := n
  U := fun i ↦ ((U i).obj : Over S).left
  map := fun i ↦ (f i).hom.left
  isAffine := hU_affine

/-- A presheaf on a full subcategory satisfies the finite affine standard
cover sheaf condition on objects with an affine presentation. -/
def IsSheaf {S : Scheme.{u}} (C : ObjectProperty (Over S))
    (τ : StandardTopology) (F : C.FullSubcategoryᵒᵖ ⥤ Type v) : Prop :=
  ∀ {n : ℕ} {X : C.FullSubcategory} (U : Fin n → C.FullSubcategory)
    (f : ∀ i, U i ⟶ X)
    (hU_affine : ∀ i, IsAffine ((U i).obj : Over S).left),
      Scheme.Over.HasAffinePresentation (X.obj : Over S) →
        τ.IsCover (coverFamily C U f hU_affine) →
          Presieve.IsSheafFor F (Presieve.ofArrows U f)

end Affine

end StandardTopology

end

end AlgebraicGeometry
