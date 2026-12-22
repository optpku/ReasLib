/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Over
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientPresheaf
public import Mathlib.CategoryTheory.ObjectProperty.InheritedFromHom
public import ReasLib.AlgebraicGeometry.AffineScheme.StandardMorphisms
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardFpqc
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardSmooth
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardSyntomic.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Cover
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Hom
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.EtaleEquivalenceRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.KernelPair
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteComponents
import Mathlib.Tactic.CrossRefAttribute

/-!
# Absolute normalization of algebraic spaces

Normalize an étale presentation and sheafify its quotient for the fppf topology.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Limits Opposite

noncomputable section

universe u

open AlgebraicGeometry.Scheme.Normalization AlgebraicGeometry.Scheme.FppfSheafification

namespace AlgebraicGeometry.AlgebraicSpace

/-- An étale atlas scheme of `X` whose quasi-compact opens have finitely many irreducible
components, extracted from the class field
`HasFiniteIrreducibleComponentsOnCompactOpens.exists_finiteComponents_etaleCover`. -/
def finiteComponentsScheme {S : Scheme.{u}} (X : AlgebraicSpace S)
    [hX : HasFiniteIrreducibleComponentsOnCompactOpens X] : Over S :=
  Exists.choose hX.exists_finiteComponents_etaleCover

/-- The chosen finite-components étale atlas morphism `ofOver U ⟶ X`. -/
def finiteComponentsAtlas {S : Scheme.{u}} (X : AlgebraicSpace S)
    [hX : HasFiniteIrreducibleComponentsOnCompactOpens X] :
    ofOver (finiteComponentsScheme X) ⟶ X :=
  Exists.choose (Exists.choose_spec hX.exists_finiteComponents_etaleCover)

/-- The chosen finite-components atlas is representable and étale as a presheaf morphism. -/
theorem finiteComponentsAtlas_presheaf_etale {S : Scheme.{u}} (X : AlgebraicSpace S)
    [hX : HasFiniteIrreducibleComponentsOnCompactOpens X] :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (finiteComponentsAtlas X) :=
  (Exists.choose_spec (Exists.choose_spec hX.exists_finiteComponents_etaleCover)).1

/-- The chosen finite-components atlas is étale-locally surjective. -/
theorem finiteComponentsAtlas_locallySurjective {S : Scheme.{u}} (X : AlgebraicSpace S)
    [hX : HasFiniteIrreducibleComponentsOnCompactOpens X] :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (finiteComponentsAtlas X) :=
  (Exists.choose_spec (Exists.choose_spec hX.exists_finiteComponents_etaleCover)).2.1

/-- The source of the chosen finite-components atlas has finitely many irreducible
components on compact opens. -/
instance instHasFiniteIrreducibleComponentsOnCompactOpens_finiteComponentsScheme
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    [hX : HasFiniteIrreducibleComponentsOnCompactOpens X] :
    Scheme.HasFiniteIrreducibleComponentsOnCompactOpens (finiteComponentsScheme X).left :=
  (Exists.choose_spec (Exists.choose_spec hX.exists_finiteComponents_etaleCover)).2.2

/-- The represented kernel pair `R = U ×_X U` of the chosen finite-components atlas. -/
def finiteComponentsRelation {S : Scheme.{u}} (X : AlgebraicSpace S)
    [HasFiniteIrreducibleComponentsOnCompactOpens X] :
    PreRelation (finiteComponentsScheme X) :=
  kernelPair (finiteComponentsAtlas X) (finiteComponentsAtlas_presheaf_etale X).rep

namespace finiteComponentsRelation

end finiteComponentsRelation

namespace Normalization

end Normalization

end AlgebraicGeometry.AlgebraicSpace
