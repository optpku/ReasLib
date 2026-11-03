/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.GenericFlatness.Cokernel
import StacksCheckRecall

@[expose] public section

universe uR uA uB uM uN

/- Lemma 37.54.4: for finite-type maps `R → A → B` from a Noetherian domain and
an `A`-linear map from a finite `A`-module to a finite `B`-module, the cokernel
becomes flat over `R` after inverting a suitable nonzero element of `R`. -/

