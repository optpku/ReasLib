/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.CohenMacaulay
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped ENat

universe u

/- Lemma 47.16.7 (1): For a finite module over a Noetherian local ring, being zero or
Cohen-Macaulay is equivalent to derived Ext into a normalized dualizing complex being
nonzero in at most one degree. -/

/- Lemma 47.16.7 (2): For a finite module over a Noetherian local ring, being zero or
Cohen-Macaulay is equivalent to derived Ext vanishing in every degree in the zero-support
case, or away from the negative support dimension otherwise. -/

/- Lemma 47.16.7 (3): Degree-`-d` Ext into a normalized dualizing complex is an
anti-auto-equivalence of finite Cohen-Macaulay modules of depth `d`. -/

