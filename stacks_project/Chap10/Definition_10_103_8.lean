/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.CohenMacaulay.Maximal

@[expose] public section

/-!
# Chapter 10 Compatibility Facade

Definition 10.103.8 is owned by the neutral maximal Cohen-Macaulay module API.

@stack 00NF
-/

/- Definition 10.103.8 (Tag 00NF): `Module.MaximalCohenMacaulay R M` records the finite local
module condition `moduleDepth R M = ringKrullDim R`, with bridges to ordinary
`Module.CohenMacaulay`. -/
@[stacks 00NF "maximal Cohen-Macaulay modules"]
#check @Module.MaximalCohenMacaulay

