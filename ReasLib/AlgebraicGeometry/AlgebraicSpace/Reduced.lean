/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Properties
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.Scheme.Reduced.Etale

/-!
# Reduced algebraic spaces

An algebraic space is reduced when it admits a representable étale locally-surjective
atlas from a reduced scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space is reduced if it admits a representable étale locally-surjective
atlas whose source is a reduced scheme. -/
@[mk_iff]
class IsReduced {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- There is a representable étale locally-surjective atlas from a reduced scheme. -/
  exists_reduced_etaleCover :
    ∃ (U : Over S) (p : yoneda.obj U ⟶ X.functorOfPoints),
      (MorphismProperty.over (@Etale)).presheaf p ∧
        Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p ∧
          AlgebraicGeometry.IsReduced U.left

namespace IsReduced

end IsReduced

/-- A reduced scheme over `S`, viewed as an algebraic space, is reduced. -/
instance instIsReduced_ofOver {S : Scheme.{u}} (T : Over S)
    [AlgebraicGeometry.IsReduced T.left] :
    IsReduced (ofOver T) where
  exists_reduced_etaleCover :=
    ⟨T, 𝟙 (yoneda.obj T), ofOver_id_presheaf_etale T, ofOver_id_locallySurjective T,
      inferInstance⟩

end AlgebraicGeometry.AlgebraicSpace
