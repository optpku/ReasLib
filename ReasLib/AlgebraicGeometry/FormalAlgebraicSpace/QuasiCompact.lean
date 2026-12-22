/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.Presheaf.Reduction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Immersion
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact

/-!
# Quasi-compact formal algebraic spaces and morphisms

Object quasi-compactness is characterized by a finite affine étale atlas.
Morphism quasi-compactness is defined using the induced map of explicit reductions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace.ReductionData

private theorem quasiCompact_of_isIso_space {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [IsIso f] :
    AlgebraicSpace.QuasiCompact f := by
  constructor
  intro Z P g pZ pX hZ sq
  haveI : IsIso pZ := sq.isIso_fst_of_isIso
  let eSpace : P ≅ Z := asIso pZ
  let e : P.functorOfPoints ≅ Z.functorOfPoints :=
    { hom := eSpace.hom
      inv := eSpace.inv
      hom_inv_id := eSpace.hom_inv_id
      inv_hom_id := eSpace.inv_hom_id }
  obtain ⟨U, p, hp, hs, hU⟩ :=
    AlgebraicSpace.IsQuasiCompact.exists_compact_etaleCover (X := Z)
  refine ⟨⟨U, p ≫ e.inv, ?_, ?_, hU⟩⟩
  · show (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (p ≫ e.inv)
    exact MorphismProperty.RespectsIso.postcomp _ e.inv p hp
  · show Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (p ≫ e.inv)
    letI := hs
    exact Presheaf.isLocallySurjective_comp _ p e.inv

end AlgebraicGeometry.FormalAlgebraicSpace.ReductionData

namespace AlgebraicGeometry.FormalAlgebraicSpace

namespace IsQuasiCompact

end IsQuasiCompact

end AlgebraicGeometry.FormalAlgebraicSpace
