/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.IndZariski
import StacksCheckRecall

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits

/- Lemma 61.4.5: a filtered colimit of ind-Zariski A-algebras is ind-Zariski
over A. Canonical owner: `RingHom.IndZariski.of_isColimit`. -/

