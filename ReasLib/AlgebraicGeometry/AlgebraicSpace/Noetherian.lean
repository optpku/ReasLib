/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact

/-!
# Noetherian algebraic spaces

An algebraic space is locally Noetherian when it admits a representable étale locally-surjective
atlas from a locally Noetherian scheme. It is Noetherian when it is quasi-compact, absolutely
quasi-separated, and locally Noetherian, independently of the chosen base scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space is locally Noetherian if it admits a representable étale locally-surjective
atlas whose source is a locally Noetherian scheme. -/
@[mk_iff]
class IsLocallyNoetherian {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- There is a representable étale locally-surjective atlas from a locally Noetherian scheme. -/
  exists_noetherian_etaleCover :
    ∃ (U : Over S) (p : yoneda.obj U ⟶ X.functorOfPoints),
      (MorphismProperty.over (@Etale)).presheaf p ∧
        Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p ∧
          AlgebraicGeometry.IsLocallyNoetherian U.left

namespace IsLocallyNoetherian

end IsLocallyNoetherian

/-- A locally Noetherian scheme over `S`, viewed as an algebraic space, is locally Noetherian. -/
instance instIsLocallyNoetherian_ofOver {S : Scheme.{u}} (T : Over S)
    [AlgebraicGeometry.IsLocallyNoetherian T.left] :
    IsLocallyNoetherian (ofOver T) where
  exists_noetherian_etaleCover :=
    ⟨T, 𝟙 (yoneda.obj T), ofOver_id_presheaf_etale T, ofOver_id_locallySurjective T,
      inferInstance⟩

namespace IsNoetherian

end IsNoetherian

end AlgebraicGeometry.AlgebraicSpace
