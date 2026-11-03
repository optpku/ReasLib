/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.EtaleCohomology.CechDescent
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [IsFinite f] [Surjective f] [(Arrow.mk f).HasCechNerve]
variable (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [Abelian (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasInjectiveResolutions (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasTerminal Y.Etale]
variable [(siteAbelianSectionsFunctor Y.smallEtaleTopology (terminal Y.Etale)).Additive]
variable [∀ n : ℕ, HasSheafify (finiteCechScheme f n).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ n : ℕ, Abelian (Sheaf (finiteCechScheme f n).smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ n : ℕ,
  HasInjectiveResolutions (Sheaf (finiteCechScheme f n).smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ n : ℕ, HasTerminal (finiteCechScheme f n).Etale]
variable [∀ n : ℕ,
  (siteAbelianSectionsFunctor (finiteCechScheme f n).smallEtaleTopology
    (terminal (finiteCechScheme f n).Etale)).Additive]

/- Lemma 59.55.5 (1): for a surjective finite morphism, the augmented Čech sheaf complex is exact. -/

/- Lemma 59.55.5 (2): the finite Čech spectral sequence has the stated first page and abutment. -/

/- Lemma 59.55.5 (3): the finite Čech spectral sequence is functorial in the coefficient sheaf. -/

end AlgebraicGeometry.Scheme.Etale
