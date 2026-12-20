/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.LocalizationAway
public import ReasLib.CategoryTheory.DerivedCategory.Ext
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalent localization-away vanishing criteria

This file owns the seven mathematical conditions in Stacks Lemma 15.92.1 as small predicates and
atomic equivalences.  It deliberately does not package them as one large conjunction.  The
Milnor product map is defined from an explicit product cone, so its data does not depend on a
locally selected `HasProduct` instance.

@stack 091P
-/

@[expose] public section

noncomputable section

open CategoryTheory.Limits
open scoped DerivedExt

universe u

namespace CategoryTheory.DerivedCategory.LocalizationAway

variable {A : Type u} [CommRing A]

/-- Vanishing of every derived extension group from `A_f[0]` to `K`.  Integer degrees are used
because the second argument is an arbitrary derived object. -/
@[stacks 091P "all-degree localization-away Ext vanishing"]
def extVanishing (f : A) (K : DerivedCategory (ModuleCat A)) : Prop :=
  ∀ n : ℤ, Subsingleton (Ext⁽n⁾((DerivedCategory.singleFunctor (ModuleCat A) (0 : ℤ)).obj
    (ModuleCat.of A (Localization.Away f)), K))

/-- Vanishing of `T(H^p(K)[0], f)` in every cohomological degree `p`. -/
@[stacks 091P "cohomologywise localization-away T vanishing"]
def cohomologyTVanishing
    [MonoidalCategory (DerivedCategory (ModuleCat A))]
    (H : MonoidalClosed (DerivedCategory (ModuleCat A)))
    (f : A) (K : DerivedCategory (ModuleCat A)) : Prop :=
  ∀ p : ℤ, IsZero
    (localizationAwayT H f
      ((DerivedCategory.singleFunctor (ModuleCat A) (0 : ℤ)).obj
        ((DerivedCategory.homologyFunctor (ModuleCat A) p).obj K)))

/-- For every cohomology module of `K`, both `Hom_A(A_f, -)` and
`Ext^1_A(A_f, -)` vanish. -/
@[stacks 091P "cohomologywise localization-away Hom and Ext-one vanishing"]
def cohomologyLowExtVanishing (f : A) (K : DerivedCategory (ModuleCat A)) : Prop :=
  ∀ p : ℤ,
    Subsingleton
        ((ModuleCat.of A (Localization.Away f)) ⟶
          (DerivedCategory.homologyFunctor (ModuleCat A) p).obj K) ∧
      Subsingleton
        (Abelian.Ext (ModuleCat.of A (Localization.Away f))
          ((DerivedCategory.homologyFunctor (ModuleCat A) p).obj K) 1)

/-- An explicitly supplied product cone for the multiplication-by-`f` tower on `K`. -/
@[stacks 091P "localization-away tower product cone"]
abbrev ProductCone (f : A) (K : DerivedCategory (ModuleCat A)) :=
  LimitCone (Discrete.functor
    (SequentialInverseSystem.family (localizationAwayTower f K)))

/-- The Milnor endomorphism on an explicitly supplied product of the multiplication-by-`f`
tower.  Its components are `(x_n) ↦ (x_n - f x_{n+1})`. -/
@[stacks 091P "localization-away Milnor product difference"]
abbrev productDifference (f : A) (K : DerivedCategory (ModuleCat A))
    (P : ProductCone f K) : P.cone.pt ⟶ P.cone.pt :=
  SequentialInverseSystem.Milnor.ProductCone.difference (localizationAwayTower f K) P

/-! A product cone is kept explicit here because this leaf is also usable in derived categories
where countable products have not yet been installed as a global instance. -/

/-- The Milnor difference is invertible for one explicitly supplied product cone. -/
@[stacks 091P "localization-away product-difference isomorphism criterion"]
def productDifferenceIsIsoAt (f : A) (K : DerivedCategory (ModuleCat A))
    (P : ProductCone f K) : Prop :=
  IsIso (productDifference f K P)

/-- The source-facing product criterion includes an explicit existence gate and is independent of
which supplied product cone is chosen. -/
@[stacks 091P "localization-away product-difference isomorphism criterion"]
def productDifferenceIsIso (f : A) (K : DerivedCategory (ModuleCat A)) : Prop :=
  Nonempty (ProductCone f K) ∧ ∀ P : ProductCone f K, productDifferenceIsIsoAt f K P

end CategoryTheory.DerivedCategory.LocalizationAway
