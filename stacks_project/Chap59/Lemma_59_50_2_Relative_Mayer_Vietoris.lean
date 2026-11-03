/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.RelativeMayerVietoris
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

variable (X Y : Scheme.{u}) (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
variable [HasWeakSheafify X.smallEtaleTopology (Type u)]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]

/- Lemma 59.50.2 (Relative Mayer-Vietoris) (1): the relative long exact sequence
on `Yₑₜ` is exact, including its augmented degree-zero window, and its degree-zero
direct-image functor is naturally isomorphic to ordinary `f_*`. -/

variable (n : ℕ) {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)

/- Lemma 59.50.2 (Relative Mayer-Vietoris) (2): the relative Mayer–Vietoris
windows are functorial in the abelian coefficient sheaf. -/

