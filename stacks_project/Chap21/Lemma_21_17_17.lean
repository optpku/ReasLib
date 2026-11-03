/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.KFlat.Factorization
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 21.17.17

K-flat homotopy factorization is owned by the ringed-site ReasLib leaf.  The chapter keeps the
homotopy, termwise-flat, and degreewise-flat formulations as separate recalls, with no local
monoidal or additive instance reconstruction.
-/

open SheafOfModules.RingedSite

/- Lemma 21.17.17 (0G7D) (1): factorization through a K-flat quasi-isomorphism up to homotopy. -/

/- Lemma 21.17.17 (0G7D) (2): termwise-flat source data can be preserved by the factorization. -/

/- Lemma 21.17.17 (0G7D) (3): degreewise flatness is the source-facing specialization. -/

