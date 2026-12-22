/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LimitPreservingOnObjects
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Limit-preserving 1-morphisms of groupoid fibrations

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` is limit
preserving when every directed inverse limit of affine schemes over `S` makes
the square of fibre categories 2-cartesian. This is encoded by essential
surjectivity of the on-objects comparison together with pullback squares of
fibre Hom-colimits.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits TypeCat
open CategoryTheory.Functor
open CategoryTheory.Functor.Fiber
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

open LimitPreservingOnObjects

-- Rewriting these comparisons requires reducing the fibre and bicategory wrappers.
set_option backward.isDefEq.respectTransparency false

@[reassoc] private theorem restriction_hom_fac {S : Scheme.{u}} {X : GroupoidsOver S}
    {U V : Over S} {x y : X.p.Fiber U} (φ : x ⟶ y) (g : V ⟶ U) :
    (restrictHom φ g).1 ≫ IsPreFibered.pullbackMap y.property g =
      IsPreFibered.pullbackMap x.property g ≫ φ.1 := by
  exact @IsCartesian.fac _ _ _ _ X.p _ _ _ _ g
    (IsPreFibered.pullbackMap y.property g)
    (IsPreFibered.pullbackMap.IsCartesian _ _) _
    (IsPreFibered.pullbackMap x.property g ≫ φ.1)
    (@IsHomLift.comp_lift_id_right _ _ _ _ X.p _ _ _ _ _ g
      (IsPreFibered.pullbackMap x.property g)
      (IsPreFibered.pullbackMap.IsCartesian _ _).toIsHomLift φ.1 φ.2)

private theorem restriction_ext {S : Scheme.{u}} {X : GroupoidsOver S}
    {U V : Over S} (y : X.p.Fiber U) (g : V ⟶ U) {z : X.p.Fiber V}
    {φ ψ : z ⟶ restrictObj y g}
    (h : φ.1 ≫ IsPreFibered.pullbackMap y.property g =
      ψ.1 ≫ IsPreFibered.pullbackMap y.property g) : φ = ψ := by
  apply Subtype.ext
  exact @IsCartesian.ext _ _ _ _ X.p _ _ _ _ g
    (IsPreFibered.pullbackMap y.property g)
    (IsPreFibered.pullbackMap.IsCartesian _ _) _ φ.1 ψ.1 φ.2 ψ.2 h

private theorem restriction_comp {S : Scheme.{u}} {X : GroupoidsOver S}
    {U V : Over S} {x y z : X.p.Fiber U} (φ : x ⟶ y) (ψ : y ⟶ z) (g : V ⟶ U) :
    restrictHom (φ ≫ ψ) g = restrictHom φ g ≫ restrictHom ψ g := by
  apply restriction_ext
  change (restrictHom (φ ≫ ψ) g).1 ≫ _ =
    ((restrictHom φ g).1 ≫ (restrictHom ψ g).1) ≫ _
  simp only [Category.assoc, restriction_hom_fac, restriction_hom_fac_assoc]
  rfl

namespace LimitPreserving

end LimitPreserving

end AlgebraicGeometry.Groupoids.Hom
