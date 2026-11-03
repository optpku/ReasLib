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
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

section

variable {X : TopCat.{u}} (U : Opens X)

/- Lemma 6.31.10 (1): extension by zero of sheaves of abelian groups along an open inclusion is
fully faithful. -/

/- Lemma 6.31.10 (2): a sheaf of abelian groups lies in the essential image of extension by zero
from an open subset exactly when its stalks away from that subset are zero. -/

end
