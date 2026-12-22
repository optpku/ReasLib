/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck.Map
public import ReasLib.CategoryTheory.DisplayedCategory.Total.Transport
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck.Degeneration
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Acyclicity

/-!
# Terms of the étale Leray spectral sequence

For an abelian étale sheaf on the source of a scheme morphism, this module
defines the second-page terms and abutment of étale Leray using the
Grothendieck construction for direct image followed by global sections. It
also defines higher direct images and étale cohomology as right-derived
functors, including the map on cohomology induced by a morphism of sheaves.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor.RightDerived
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

section Leray

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [Abelian (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [Abelian (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory AddCommGrpCat.{u}]
variable [EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [EnoughInjectives (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasInjectiveResolutions (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasInjectiveResolutions (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
variable [(etaleAbelianPushforward f).Additive]
variable [HasTerminal Y.Etale] [HasTerminal X.Etale]
variable [(siteAbelianSectionsFunctor Y.smallEtaleTopology (terminal Y.Etale)).Additive]
variable [(siteAbelianSectionsFunctor X.smallEtaleTopology (terminal X.Etale)).Additive]

/-- Canonical `(p, q)` second-page target of étale Leray. -/
abbrev etaleLeray_pageTwo (p : ℕ) (q : ℤ) : AddCommGrpCat.{u} :=
  Grothendieck.pageTwo
    (siteAbelianSectionsFunctor Y.smallEtaleTopology (terminal Y.Etale))
    (Bounded.functor (etaleAbelianPushforward f))
    ((DerivedCategory.Plus.singleFunctor
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) 0).obj F) p q

/-- Canonical degree-`n` abutment of étale Leray. -/
abbrev etaleLeray_abutment (n : ℤ) : AddCommGrpCat.{u} :=
  Grothendieck.abutment
    (Bounded.functor
      (etaleAbelianPushforward f ⋙
        siteAbelianSectionsFunctor Y.smallEtaleTopology (terminal Y.Etale)))
    ((DerivedCategory.Plus.singleFunctor
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) 0).obj F) n

/-- The degree-`q` right-derived direct image of an abelian small-étale sheaf along `f`. -/
abbrev etaleHigherDirectImage (q : ℕ) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
  ((etaleAbelianPushforward f).rightDerived q).obj F

/-- Étale cohomology of an abelian sheaf on the small étale site of `S`. -/
abbrev etaleCohomology (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    [Abelian (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasInjectiveResolutions (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasTerminal S.Etale]
    [(siteAbelianSectionsFunctor S.smallEtaleTopology (terminal S.Etale)).Additive]
    (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    AddCommGrpCat.{u} :=
  ((siteAbelianSectionsFunctor S.smallEtaleTopology (terminal S.Etale)).rightDerived n).obj G

end Leray

section CohomologyMap

variable {S : Scheme.{u}}
variable [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
variable [Abelian (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasInjectiveResolutions (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasTerminal S.Etale]
variable [(siteAbelianSectionsFunctor S.smallEtaleTopology (terminal S.Etale)).Additive]

/-- Induced map on étale cohomology of abelian sheaves along a morphism of sheaves. -/
def etaleCohomology_map {F G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : F ⟶ G) (n : ℕ) :
    etaleCohomology S F n ⟶ etaleCohomology S G n :=
  ((siteAbelianSectionsFunctor S.smallEtaleTopology (terminal S.Etale)).rightDerived n).map φ

/-- Evaluating `etaleCohomology_map` recovers the right-derived sections functor on morphisms. -/
theorem etaleCohomology_map_eq {F G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : F ⟶ G) (n : ℕ) :
    etaleCohomology_map φ n =
      ((siteAbelianSectionsFunctor S.smallEtaleTopology (terminal S.Etale)).rightDerived n).map φ :=
  rfl

end CohomologyMap

end AlgebraicGeometry.Scheme.Etale
