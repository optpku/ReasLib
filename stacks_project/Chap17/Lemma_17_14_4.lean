/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u

/- Lemma 17.14.4 (01C9): a locally free module sheaf over a ringed space with nontrivial
structure-sheaf stalks admits a locally constant rank function recording every local free-basis
cardinality. -/

#check @SheafOfModules.IsRankFunction

#check @SheafOfModules.rankAtStalk

