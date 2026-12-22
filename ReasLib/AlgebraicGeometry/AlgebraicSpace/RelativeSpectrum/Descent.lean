/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.MapOver
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Atlas
public import ReasLib.AlgebraicGeometry.Scheme.EtaleEquivalenceRelation

/-!
# The relative-spectrum descent relation

Restrict the given algebra to the supplied atlas and its represented kernel
pair. Actual chart-spectrum maps lift the two projections to the constructed
affine spectra; their product gives the relation used by étale descent.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The supplied atlas, as a chart in the presentation of the small étale site. -/
def relativeSpectrumAtlasChart (X : AlgebraicSpace S) : smallEtaleSite X :=
  smallEtaleSite.mk (atlasHom X)

/-- The represented kernel pair, as a chart over the algebraic space. -/
def relativeSpectrumKernelChart (X : AlgebraicSpace S) : smallEtaleSite X :=
  smallEtaleSite.mk (atlasKernelPairHom X)

/-- The first actual kernel-pair projection, retaining its triangle over X. -/
def relativeSpectrumKernelChart_t (X : AlgebraicSpace S) :
    relativeSpectrumKernelChart X ⟶ relativeSpectrumAtlasChart X :=
  MorphismProperty.CostructuredArrow.homMk (atlasKernelPair_t X) trivial rfl

/-- The second actual kernel-pair projection, retaining its triangle over X. -/
def relativeSpectrumKernelChart_s (X : AlgebraicSpace S) :
    relativeSpectrumKernelChart X ⟶ relativeSpectrumAtlasChart X :=
  MorphismProperty.CostructuredArrow.homMk (atlasKernelPair_s X) trivial
    (atlasKernelPair_t_comp_eq_s_comp X).symm

end AlgebraicGeometry.AlgebraicSpace
