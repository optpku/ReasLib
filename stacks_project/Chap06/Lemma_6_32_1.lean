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

universe u v

variable {X : TopCat.{u}} {Z : Set X}

/- Lemma 6.32.1: the stalk comparison at points of a closed subset, terminality outside it, and
the pullback-pushforward counit are all owned by the subset-inclusion sheaf formalism. -/
@[stacks 00AE "stalks at points of the closed subset agree with the original stalks"]
#check TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing

