/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import ReasLib.Algebra.PolynomialSite.Differentials
public import ReasLib.AlgebraicTopology.SimplicialObject.PolynomialAugmentation
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced
public import ReasLib.CategoryTheory.Functor.Derived.Model
public import ReasLib.RingTheory.CotangentComplex.NaiveComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Cotangent.PolynomialSiteVanishing
public import ReasLib.RingTheory.CotangentComplex.Comparison
public import ReasLib.AlgebraicGeometry.RingedSite.Cotangent.PolynomialSiteTor

/-!
# Spectral-sequence comparison of `𝒥/𝒥²` with the cotangent complex

The degree-two spectral-sequence differential on `C_{B/A}` is an
isomorphism; `ker(d)` and `coker(d)` are constant on the surjective subcategory `C'_{B/A}`.
These give the identifications `H_n(C_{B/A}, 𝒥/𝒥²) ≅ H^{-n}(L_{B/A})` for `n ≥ 2` and
`H^{-2}(L_{B/A}) ≅ H_0(C_{B/A}, Tor_1^O(𝒥, underline{B}))`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Algebra
open Algebra.PolynomialSite
open CommAlgCat.Over.Polynomial
open CommAlgCat.Over.Polynomial.Site
open scoped CategoryTheory

noncomputable section

universe u q q'

namespace Algebra

/-- The object property on polynomial arrows `P ⟶ B` of having a surjective structure map. -/
abbrev isSurjectiveOver (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    ObjectProperty (PolynomialOver A B) :=
  fun X ↦ Function.Surjective (algebraToBase X).algebraMap

/-- The full subcategory of polynomial arrows `P ⟶ B` with surjective structure map. -/
abbrev PolynomialOverSurjective (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :=
  (isSurjectiveOver A B).FullSubcategory

end Algebra

namespace Algebra.PolynomialSite

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q'} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)]

/-- Restriction of a sheaf on `C_{B/A}` along the inclusion of the surjective subcategory
`C'_{B/A}`. -/
def restrictSurjective (F : (PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) :
    ((PolynomialOverSurjective A B)ᵒᵖ)ᵒᵖ ⥤ ModuleCat.{u} B :=
  (isSurjectiveOver A B).ι.op.op ⋙ F

end Algebra.PolynomialSite

namespace Algebra.CotangentComplex

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q'} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)]

open Algebra.PolynomialSite

end Algebra.CotangentComplex
