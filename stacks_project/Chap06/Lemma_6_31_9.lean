/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.ExtensionByInitial
import StacksCheckRecall

@[expose] public section

open TopCat TopologicalSpace
open CategoryTheory

noncomputable section

universe u

section

variable {X : TopCat.{u}} (U : Opens X)

/- Lemma 6.31.9 (1): extension by the empty type along an open inclusion is fully faithful on
sheaves of types. -/

/- Lemma 6.31.9 (2): a sheaf of types lies in the essential image of extension by the empty type
exactly when all stalks outside the open subset are empty. -/

end
