/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.Noetherian
import StacksCheckRecall

/-!
# Lemma 15.45.3

@stack 06LJ
-/

@[expose] public section

/-! # Lemma 15.45.3: Noetherianity and henselization -/

/- Lemma 15.45.3, equivalence (1)-(3): a local ring is Noetherian exactly when a henselization,
or a strict henselization, is Noetherian. -/

/- Lemma 15.45.3 (a): the completions of the henselization and strict henselization are
Noetherian complete local rings. -/

/- Lemma 15.45.3 (b): the base completion and henselization completion are canonically
isomorphic. -/

/- Lemma 15.45.3 (c): both henselization-to-completion maps are flat. -/

/- Lemma 15.45.3 (d): the map from the base completion to the strict-henselization completion is
formally smooth in the target maximal-ideal topology. -/

/- Lemma 15.45.3 (e): the strict henselization of the base completion is the canonical tensor
base change of the chosen strict henselization. -/

/- Lemma 15.45.3 (f): completing that strict base-change model recovers the strict-henselization
completion. -/

