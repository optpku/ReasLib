/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.TorAmplitude.Retracts

@[expose] public section

/-!
# Lemma 15.67.7

@stack 066G
-/

open CategoryTheory
open CategoryTheory.Limits

universe u

/- Lemma 15.67.7: both summands of a biproduct inherit its Tor-amplitude interval. -/
/- The two projections of Lemma 15.67.7 are available separately for downstream use. -/
