/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.GenericFlatness.Localization

/-!
# Principal-localization transport for generic flatness

This leaf records the functoriality of `LocalizationCondition` under principal
localization.  Its statements use `LocalizationCondition.away` so that the
relative scalar action is fixed explicitly and never enters global instance
search.
-/

@[expose] public section

universe u v w

namespace GenericFlatness.LocalizationCondition

end GenericFlatness.LocalizationCondition
