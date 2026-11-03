/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Pushout.AdmissibleSpan.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

variable {S : AlgebraicGeometry.Scheme.{u}}
  {Z X Y : Over S} {Z' X' Y' : AlgebraicGeometry.Scheme.{u}}
  (i : Z ⟶ X) (j : Z ⟶ Y) (i' : Z' ⟶ X') (j' : Z' ⟶ Y')
  (f : X' ⟶ X.left) (g : Y' ⟶ Y.left) (h : Z' ⟶ Z.left)
  [AlgebraicGeometry.Scheme.Pushout.IsAdmissibleSpan i j]
  [AlgebraicGeometry.IsSeparated f] [AlgebraicGeometry.LocallyOfFiniteType f]
  [AlgebraicGeometry.LocallyQuasiFinite f]
  [AlgebraicGeometry.IsSeparated g] [AlgebraicGeometry.LocallyOfFiniteType g]
  [AlgebraicGeometry.LocallyQuasiFinite g]
  [AlgebraicGeometry.IsSeparated h] [AlgebraicGeometry.LocallyOfFiniteType h]
  [AlgebraicGeometry.LocallyQuasiFinite h]
  (hX : IsPullback i' h f i.left) (hY : IsPullback j' h g j.left)

/- Lemma 37.67.6: a cartesian morphism to an admissible span, whose vertical maps are
separated and locally quasi-finite, induces an upper pushout. -/

variable [HasPushout i' j']

