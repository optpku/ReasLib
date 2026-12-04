/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Pushout.AdmissibleSpan.Existence
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.IndQuasiAffine.LocallyQuasiFinite

/-!
# Pullback diagrams for admissible spans

This module sets up the comparison of a span of schemes with an admissible span over a
base. The squares on the two legs of the span are pullbacks, and the three comparison
morphisms are separated, locally of finite type, and locally quasi-finite.

The public imports provide pushout existence for admissible spans and results relating
locally quasi-finite morphisms to ind-quasi-affine morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Pushout.IsAdmissibleSpan

-- This is not an instance because `hX` and `hY` cannot be inferred from `HasPushout i' j'`.

variable {S : Scheme.{u}} {Z X Y : Over S} {Z' X' Y' : Scheme.{u}}
  (i : Z ⟶ X) (j : Z ⟶ Y) (i' : Z' ⟶ X') (j' : Z' ⟶ Y')
  (f : X' ⟶ X.left) (g : Y' ⟶ Y.left) (h : Z' ⟶ Z.left)
  [spanAdmissible : IsAdmissibleSpan i j]
  [fSeparated : IsSeparated f] [fFiniteType : LocallyOfFiniteType f]
  [fQuasiFinite : LocallyQuasiFinite f]
  [gSeparated : IsSeparated g] [gFiniteType : LocallyOfFiniteType g]
  [gQuasiFinite : LocallyQuasiFinite g]
  [hSeparated : IsSeparated h] [hFiniteType : LocallyOfFiniteType h]
  [hQuasiFinite : LocallyQuasiFinite h]
  (hX : IsPullback i' h f i.left) (hY : IsPullback j' h g j.left)

include spanAdmissible fSeparated fFiniteType fQuasiFinite
  gSeparated gFiniteType gQuasiFinite hSeparated hFiniteType hQuasiFinite hX hY

end AlgebraicGeometry.Scheme.Pushout.IsAdmissibleSpan
