/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints

/-!
# Quasi-compact algebraic spaces

An algebraic space is quasi-compact when it admits a representable étale locally-surjective
atlas from a quasi-compact scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space is quasi-compact if it admits a representable étale locally-surjective
atlas whose source is a quasi-compact scheme. -/
@[mk_iff]
class IsQuasiCompact {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- There is a representable étale locally-surjective atlas from a quasi-compact scheme. -/
  exists_compact_etaleCover :
    ∃ (U : Over S) (p : yoneda.obj U ⟶ X.functorOfPoints),
      (MorphismProperty.over (@Etale)).presheaf p ∧
        Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p ∧
          CompactSpace U.left

namespace IsQuasiCompact

end IsQuasiCompact

/-- A quasi-compact scheme over `S`, viewed as an algebraic space, is quasi-compact. -/
instance instIsQuasiCompact_ofOver {S : Scheme.{u}} (T : Over S) [CompactSpace T.left] :
    IsQuasiCompact (ofOver T) where
  exists_compact_etaleCover :=
    ⟨T, 𝟙 (yoneda.obj T), ofOver_id_presheaf_etale T, ofOver_id_locallySurjective T,
      inferInstance⟩

/-- The morphism property of algebraic spaces whose source is quasi-compact whenever the
target is quasi-compact. -/
def quasiCompactSource {S : Scheme.{u}} : MorphismProperty (AlgebraicSpace S) :=
  fun {X Y} _ ↦ IsQuasiCompact Y → IsQuasiCompact X

/-- A morphism `f : X ⟶ Y` of algebraic spaces over `S` is quasi-compact if for every
quasi-compact algebraic space `Z` and morphism `Z ⟶ Y`, the fibre product `Z ×_Y X` is
quasi-compact. -/
@[mk_iff]
class QuasiCompact {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- The vertex of an `IsPullback` square for `f` is quasi-compact whenever the test
  object is quasi-compact. -/
  pullback_isQuasiCompact {Z P : AlgebraicSpace S} {g : Z ⟶ Y} {pZ : P ⟶ Z} {pX : P ⟶ X}
    [IsQuasiCompact Z] : IsPullback pZ pX g f → IsQuasiCompact P

namespace QuasiCompact

end QuasiCompact

end AlgebraicGeometry.AlgebraicSpace
