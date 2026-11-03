/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.AlmostCocontinuous.Colimits
public import StacksCheckRecall.CommandCrossRef

/-!
# Lemma 7.42.6

The source specializations are direct consequences of the finite connected
colimit API for almost cocontinuous pushforward.
-/

@[expose] public section

open CategoryTheory Limits

universe u₁ u₂ v₁ v₂ w

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
variable [K.WEqualsLocallyBijective (Type w)]
variable [u.IsContinuous J K] 

/- Lemma 7.42.6 (08LS) (1): the direct image associated to a continuous almost
cocontinuous functor commutes with pushouts. -/

/- Lemma 7.42.6 (08LS) (2): the same direct image commutes with coequalizers. -/

