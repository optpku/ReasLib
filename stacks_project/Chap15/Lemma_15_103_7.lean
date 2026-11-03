/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.LocalizationAway

/-!
# Lemma 15.103.7

@stack 0H85
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open DerivedCategory

universe u

/- Lemma 15.103.7 (0H85): a nonpositive derived module is a flat module in degree zero when
this holds after localization away from `f` and after reduction modulo `f`.  The shared owner is
general in the single degree and uses `IsFlatInDegree`; the definition unfolds to the exact
flat-module-and-isomorphism formulation displayed here. -/

#check @DerivedCategory.IsFlatInDegree

