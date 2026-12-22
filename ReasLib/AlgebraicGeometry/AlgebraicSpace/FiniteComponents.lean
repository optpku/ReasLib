/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Irreducible
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents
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
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.Topology.KrullDimension.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase

/-!
# Finite irreducible components on compact opens of algebraic spaces

An algebraic space has finitely many irreducible components on compact opens when some
(equivalently every) surjective étale scheme atlas has that scheme-level property, equivalently
when every quasi-compact étale algebraic space over it has finitely many codimension-0 points
and finitely many irreducible components on its space of points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace finiteCodimZeroOnEtaleCompact

end finiteCodimZeroOnEtaleCompact

namespace finiteIrreducibleComponentsOnEtaleCompact

end finiteIrreducibleComponentsOnEtaleCompact

/-- An algebraic space has finitely many irreducible components on compact opens if it
admits a representable étale locally-surjective atlas whose source scheme has finitely many
irreducible components on every quasi-compact open. -/
@[mk_iff]
class HasFiniteIrreducibleComponentsOnCompactOpens {S : Scheme.{u}}
    (X : AlgebraicSpace S) : Prop where
  /-- There is a representable étale locally-surjective atlas from a scheme with finitely
  many irreducible components on compact opens. -/
  exists_finiteComponents_etaleCover :
    existsSurjectiveEtale
      (fun U : Scheme.{u} ↦ Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U) X

namespace HasFiniteIrreducibleComponentsOnCompactOpens

end HasFiniteIrreducibleComponentsOnCompactOpens

/-- A scheme over `S` with finitely many irreducible components on compact opens, viewed as
an algebraic space, has that property. -/
instance instHasFiniteIrreducibleComponentsOnCompactOpens_ofOver {S : Scheme.{u}}
    (T : Over S) [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens T.left] :
    HasFiniteIrreducibleComponentsOnCompactOpens (ofOver T) where
  exists_finiteComponents_etaleCover :=
    existsSurjectiveEtale.of (𝟙 (ofOver T)) (ofOver_id_presheaf_etale T)
      (ofOver_id_locallySurjective T) inferInstance

namespace HasFiniteIrreducibleComponentsOnCompactOpens

end HasFiniteIrreducibleComponentsOnCompactOpens

end AlgebraicGeometry.AlgebraicSpace
