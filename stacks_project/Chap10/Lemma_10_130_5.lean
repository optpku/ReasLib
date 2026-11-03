/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.CohenMacaulay.Fiber.Locus

@[expose] public section

/-!
# Cohen--Macaulay Fiber-Locus Topology Recall

The source packages two independent consequences of flat finite presentation:
openness of the locus and density of its restriction to every residue-field
fiber.  The shared API keeps those consequences atomic.

@stack 00RI
-/

/- Lemma 10.130.5, tag 00RI (1): for a flat finitely presented algebra, the
Cohen--Macaulay residue-field fiber locus is open. -/

/- Lemma 10.130.5, tag 00RI (2): on every finite-type residue-field fiber, the induced
Cohen--Macaulay locus is dense. -/

