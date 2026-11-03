/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.FittingIdeal.Etale
import StacksCheckRecall

@[expose] public section

open scoped FittingIdeal

universe u v

/- Lemma 38.30.4: for a finite locally free algebra whose principal localization
is étale, the extended zeroth Fitting ideal factors through the extended ideal; if the
original ideal is finitely generated, so are the Fitting ideal and the factor ideal. -/

