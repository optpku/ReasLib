/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.DirectImage
public import ReasLib.CategoryTheory.Sites.HigherDirectImage
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open AlgebraicGeometry
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasExt (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasInjectiveResolutions
  (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
/- Lemma 59.51.6 (1) -/

/- Lemma 59.51.6 (2) -/

end AlgebraicGeometry.Scheme
