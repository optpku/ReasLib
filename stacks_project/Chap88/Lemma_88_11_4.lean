/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.AdicStar.FiniteType
import StacksCheckRecall

/-!
# Adic topologically finite type arrows of WAdm^{adic*} are stable under composition
-/

@[expose] public section

universe u

open TopologicalRing RingHom

/- Lemma 88.11.4: Consider the property `P` on arrows of `WAdm^{adic*}` defined
in Lemma 88.11.1. Then `P` is stable under composition as defined in Formal
Spaces, Remark 87.21.13. -/

