/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.WeakSolution.WeaklyUnramifiedBaseChange
import StacksCheckRecall

@[expose] public section

/-!
@stack 09ER
# Lemma 15.116.3

The finite-separable totally ramified base-change consequences are owned by ReasLib.  The raw
tensor field theorem and the normalized integral-closure/DVR bridge remain separately named, so
later statements can use only the piece they need.
-/

open DVR.Field
open IsExtensionOfDiscreteValuationRings

/- Lemma 15.116.3 (1): the fraction-field tensor product is a field. -/

/- Lemma 15.116.3 (2): the source integral closure is a DVR. -/

/- Lemma 15.116.3 (3): the target normalized integral closure is a DVR. -/

/- Lemma 15.116.3 (4): the normalized map is exposed as a weak solution. -/

/- Reusable two-step tower owner for later ramification-elimination statements. -/
#check @DVR.BaseChange.WeaklyUnramifiedTower

