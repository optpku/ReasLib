/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import Mathlib.AlgebraicGeometry.AffineSpace
public import ReasLib.CategoryTheory.Monoidal.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Variety

/-!
# Restriction of invertible modules along rational points

This file provides the geometric restriction maps induced by rational points of open
subschemes of affine space and compares the resulting restrictions of invertible modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.OpenAffineSpace

variable {k : Type u} [Field k] {n : ℕ}

/-- The structure morphism from an open subscheme of affine space over `Spec(k)` to its base. -/
abbrev toBase
    (U : (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of k))).Opens) :
    U.toScheme ⟶ Spec (CommRingCat.of k) :=
  U.ι ≫ (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))

/-- The fiber product of a scheme over `Spec(k)` with an open subscheme of affine space. -/
def product
    (X : Over (Spec (CommRingCat.of k)))
    (U : (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of k))).Opens) : Scheme :=
  pullback X.hom (toBase U)

/-- The morphism from a scheme to its product with an open affine-space subscheme induced by a
chosen rational point. -/
def restrictionMap
    (X : Over (Spec (CommRingCat.of k)))
    (U : (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of k))).Opens)
    (p : Spec (CommRingCat.of k) ⟶ U.toScheme)
    (hp : p ≫ toBase U = 𝟙 (Spec (CommRingCat.of k))) :
    X.left ⟶ product X U :=
  pullback.lift (𝟙 X.left) (X.hom ≫ p) (by
    simp only [Category.id_comp, Category.assoc, hp, Category.comp_id])

/-- The pullback of a module along the product section induced by a chosen rational point. -/
def restrictionModule
    (X : Over (Spec (CommRingCat.of k)))
    (U : (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of k))).Opens)
    (p : Spec (CommRingCat.of k) ⟶ U.toScheme)
    (hp : p ≫ toBase U = 𝟙 (Spec (CommRingCat.of k)))
    (ℒ : (product X U).Modules) : X.left.Modules :=
  (Scheme.Modules.pullback (restrictionMap X U p hp)).obj ℒ

end AlgebraicGeometry.Scheme.OpenAffineSpace
