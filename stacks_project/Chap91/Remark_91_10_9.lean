/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap91.Lemma_91_10_4_Obstruction
public import stacks_project.Chap91.Remark_91_10_7
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Extension.ExistenceObstruction.Naturality
import StacksCheckRecall
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of existence obstructions along morphisms of first-order thickenings

After identifying underlying topoi, a morphism of first-order thickenings of (Sh(C), 𝒪)
induces an 𝒪-module map of kernel ideals, and Ext-postcomposition in the kernel variable
sends the existence obstruction of Lemma 91.10.4 on the source thickening to the obstruction
on the target.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.FirstOrderThickening

universe u v w

/- Remark 91.10.9: after identifying underlying topoi, the source morphism of ringed topoi
from the first thickening to the second gives h.hom : 𝒪2 ⟶ 𝒪1 with h.hom ≫ π1 = π2,
and hence h.idealMap : ℐ2 ⟶ ℐ1. For the fixed module ℱ and compatible k : 𝒦2 ⟶ 𝒦1,
Ext² coefficient postcomposition sends the canonical existenceObstruction for π2 to that
for π1. -/

