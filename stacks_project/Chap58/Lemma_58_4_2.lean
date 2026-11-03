/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.GaloisFunctorDiagram
import StacksCheckRecall

@[expose] public section

open CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory

universe uC vC uC' vC' uC'' vC'' w

namespace CategoryTheory.GaloisFunctorDiagram

variable {C : Type uC} [Category.{vC} C] [GaloisCategory C]
variable {C' : Type uC'} [Category.{vC'} C'] [GaloisCategory C']
variable {C'' : Type uC''} [Category.{vC''} C''] [GaloisCategory C'']
variable {F : C ⥤ FintypeCat.{w}} [FiberFunctor F]
variable {F' : C' ⥤ FintypeCat.{w}} [FiberFunctor F']
variable {F'' : C'' ⥤ FintypeCat.{w}} [FiberFunctor F'']

/- Lemma 58.4.2 -/

end CategoryTheory.GaloisFunctorDiagram
