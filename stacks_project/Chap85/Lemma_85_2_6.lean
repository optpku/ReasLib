/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.TopCat.DiagramOpens.Injective
import StacksCheckRecall

/-!
# Lemma 85.2.6

Restriction of injective abelian sheaves from `X_Zar` to a degree-`n`
component `X_n`.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject

/- Lemma 85.2.6: restriction of injective abelian sheaves to any component of a
simplicial space preserves injectivity. -/

variable (X : SimplicialObject TopCat.{u}) (n : ℕ)
  (I : Sheaf (zariskiTopology X) AddCommGrpCat.{u}) [Injective I]

end CategoryTheory.SimplicialObject
