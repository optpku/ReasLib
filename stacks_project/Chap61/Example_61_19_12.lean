/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.FunctionSheaf
import StacksCheckRecall

/-!
# Example 61.19.12

Point functions on the small pro-étale site, their quotient by the constant
sheaf, and the affine section formula over schemes with closed separably
closed points.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.ProEt

noncomputable section

universe u

/- Example 61.19.12: the sheaf of all point-set maps on the small pro-étale site. -/

section EtaleVanishing

variable (Y : Scheme.{u}) [IsAffine Y]
    (h_closed : ∀ y : Y, IsClosed ({y} : Set Y))
    (h_res : ∀ y : Y, IsSepClosed (Y.residueField y))
    (A : Type (u + 1)) [AddCommGroup A]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
    [HasExt.{u + 1} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})]

end EtaleVanishing

