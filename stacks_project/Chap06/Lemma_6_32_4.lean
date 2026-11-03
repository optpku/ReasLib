/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.Subset
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace

noncomputable section

universe v u

/- Lemma 6.32.4: the weak-colimit algebraic-structure API uses bijectivity on morphisms and
filtered stalks; the ordinary-stalk companion is available when all colimits exist. -/

