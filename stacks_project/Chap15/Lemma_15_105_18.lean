/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.WeakDimension.One

/-!
@stack 092S
-/

@[expose] public section

universe u

/- Lemma 15.105.18 (092S): weak dimension at most one is equivalent to flatness of all ideals,
flatness of finitely generated ideals, flatness of submodules of flat modules, and the valuation
property for every prime localization. -/

#check @Ring.LocallyValuation

