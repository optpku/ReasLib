/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.Whiskering
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain.ExactFirst
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Etale.StalkGaloisModule
public import ReasLib.AlgebraicGeometry.Scheme.Etale.GaloisInvariants
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.DerivedInvariants
public import ReasLib.RepresentationTheory.Homological.ContCohomology.DiscreteCochains
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections

/-!
# Degree-zero étale cohomology over a field

For an abelian sheaf on the small étale site of the spectrum of a field, the
degree-zero cohomology functor gives an abelian group canonically isomorphic to the
group of global sections. The construction uses the identity morphism of the spectrum
as the terminal object of the site.

The imports bring together the Galois action on geometric stalks, Galois invariants,
and continuous cochains with discrete coefficients.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Action.ModuleCat
open CategoryTheory.Functor
open CategoryTheory.Functor.RightDerived
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable (K : Type u) [Field K] (s : GeometricPoint (Spec (.of K)))
variable (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})

/-- The identity object of the small étale site is the terminal étale object. -/
private def globalEtale_isTerminal (X : Scheme.{u}) :
    IsTerminal (globalEtale X) := by
  letI : MorphismProperty.ContainsIdentities
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) :=
    ⟨fun Y => (inferInstance : AlgebraicGeometry.Etale (𝟙 Y))⟩
  exact MorphismProperty.Over.mkIdTerminal @AlgebraicGeometry.Etale X

/-- Degree-zero étale cohomology as global abelian sections at the terminal
object of the small étale site. -/
private def etaleH0IsoGlobalSections
    [HasSheafify (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})] :
    (Sheaf.functorH (Spec (.of K)).smallEtaleTopology 0).obj F ≅
      (siteAbelianSectionsFunctor (Spec (.of K)).smallEtaleTopology
        (globalEtale (Spec (.of K)))).obj F :=
  (Sheaf.H.equiv₀ F (globalEtale_isTerminal (Spec (.of K)))).toAddCommGrpIso

end AlgebraicGeometry.Scheme.Etale
