/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal

/-!
# Nagata algebraic spaces

An algebraic space is Nagata when it admits a representable étale locally-surjective atlas
from a Nagata scheme, transferring `Scheme.Nagata` along étale atlases.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space is Nagata if it admits a representable étale locally-surjective atlas
whose source is a Nagata scheme. -/
@[mk_iff]
class IsNagata {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- There is a representable étale locally-surjective atlas from a Nagata scheme. -/
  exists_nagata_etaleCover :
    ∃ (U : Over S) (p : yoneda.obj U ⟶ X.functorOfPoints),
      (MorphismProperty.over (@Etale)).presheaf p ∧
        Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p ∧
          Scheme.Nagata U.left

namespace IsNagata

end IsNagata

/-- A Nagata scheme over `S`, viewed as an algebraic space, is Nagata. -/
instance instIsNagata_ofOver {S : Scheme.{u}} (T : Over S) [Scheme.Nagata T.left] :
    IsNagata (ofOver T) where
  exists_nagata_etaleCover :=
    ⟨T, 𝟙 (yoneda.obj T), ofOver_id_presheaf_etale T, ofOver_id_locallySurjective T,
      inferInstance⟩

end AlgebraicGeometry.AlgebraicSpace
