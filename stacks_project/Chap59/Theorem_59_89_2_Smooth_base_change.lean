/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap59.Lemma_59_91_6_BaseChange
public import stacks_project.Chap59.Lemma_59_29_7
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Smooth
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Etale
open CategoryTheory.Sheaf

noncomputable section

universe u

variable [∀ Z : Scheme.{u}, HasSheafify Z.smallEtaleTopology AddCommGrpCat.{u}]

/- Theorem 59.89.2 (Smooth base change): smooth inverse image commutes with
higher étale direct image for stalkwise torsion of orders invertible on the base. -/

end

end
