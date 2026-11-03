/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Topology.Sheaves.Simplicial.ProperDescent.GlobalSections

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CategoryTheory.SimplicialObject LCCat

universe u

/- Lemma 85.25.4. A proper hypercovering computes bounded-below derived global
sections through the canonical comparison for its Zariski augmentation. -/

