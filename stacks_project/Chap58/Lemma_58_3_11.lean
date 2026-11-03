/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Galois.Functoriality

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

universe u v u' v' w

variable {C : Type u} [Category.{v} C] [GaloisCategory C]
variable {C' : Type u'} [Category.{v'} C'] [GaloisCategory C']
variable (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
variable (F' : C' ⥤ FintypeCat.{w}) [FiberFunctor F']

/- Lemma 58.3.11 -/

#check (CategoryTheory.PreGaloisCategory.inducedMonoidHom F F' :
  ∀ (H : C ⥤ C'), (H ⋙ F' ≅ F) → Aut F' →* Aut F)

#check (CategoryTheory.PreGaloisCategory.functorOfContinuousHomCore F F' :
  ContinuousMonoidHom (Aut F') (Aut F) → C ⥤ C')

#check (CategoryTheory.PreGaloisCategory.forgetContAction (Aut F) :
  ContAction FintypeCat.{w} (Aut F) ⥤ FintypeCat.{w})

#check (CategoryTheory.PreGaloisCategory.fiberIso_functorToContAction F' :
  F' ≅ functorToContAction F' ⋙ forgetContAction (Aut F'))

#check (CategoryTheory.PreGaloisCategory.res_comp_forgetContAction F F' :
  ∀ h : ContinuousMonoidHom (Aut F') (Aut F),
    ContAction.res FintypeCat h ⋙ forgetContAction (Aut F') ≅ forgetContAction (Aut F))

#check (CategoryTheory.PreGaloisCategory.functorToContAction_comp_forget F :
  functorToContAction F ⋙ forgetContAction (Aut F) ≅ F)

#check (CategoryTheory.PreGaloisCategory.inv_comp_fiberIso_functorToContAction F' :
  (functorToContAction F').inv ⋙ F' ≅ forgetContAction (Aut F'))

#check (CategoryTheory.PreGaloisCategory.fiberIsoOfContinuousHom F F' :
  ∀ h : ContinuousMonoidHom (Aut F') (Aut F),
    functorOfContinuousHomCore F F' h ⋙ F' ≅ F)

#check (CategoryTheory.PreGaloisCategory.functorOfContinuousHom F F' :
  ContinuousMonoidHom (Aut F') (Aut F) → C ⥤ C')

