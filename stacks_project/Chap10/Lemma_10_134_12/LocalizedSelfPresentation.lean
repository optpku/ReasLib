/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.LocalizationAway
import StacksCheckRecall

@[expose] public section

/-!
# Localization-away support for Lemma 10.134.12

The former coordinate calculations for a particular localized self-presentation
are proof infrastructure.  The public presentation-level and canonical owners
now live in the neutral ReasLib localization-away leaf.

@stack 08JZ
-/

open scoped TensorProduct

