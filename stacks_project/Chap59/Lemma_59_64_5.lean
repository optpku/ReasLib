/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Morphism
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v w

namespace CategoryTheory.Sheaf

section Types

variable (X : Scheme.{u})
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (Type w)]
variable {F G : Sheaf X.smallEtaleTopology (Type w)} (φ : F ⟶ G)
variable [IsFiniteLocallyConstant F] [IsLocallyConstant G]

/- Lemma 59.64.5 (1): for a morphism of locally constant sheaves of sets with finite
source, an étale cover makes the morphism one between constant sheaves. -/

end Types

section AddCommGroups

variable (X : Scheme.{u})
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) AddCommGrpCat.{w}]
variable {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{w}} (φ : F ⟶ G)
variable [IsFiniteLocallyConstantAddCommGrp F] [IsLocallyConstant G]

/- Lemma 59.64.5 (2): for a morphism of locally constant sheaves of abelian groups with
finite source, an étale cover makes the morphism one between constant abelian sheaves. -/

end AddCommGroups

section Modules

variable (X : Scheme.{u})
variable {Λ : Type w} [Ring Λ]
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable {F G : Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)} (φ : F ⟶ G)
variable [IsFiniteTypeLocallyConstantModule F] [IsLocallyConstant G]

/- Lemma 59.64.5 (3): for a morphism of locally constant sheaves of `Λ`-modules with
finite-type source, an étale cover makes the morphism one between constant `Λ`-module sheaves. -/

end Modules

end CategoryTheory.Sheaf
