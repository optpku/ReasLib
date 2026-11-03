/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.ValuativeCriterion.DVR.Separated
import StacksCheckRecall

open CategoryTheory

universe u

/- Lemma 32.15.2: for a locally finite type morphism `f : X ⟶ S` with `S` locally
Noetherian, separatedness is equivalent to valuative uniqueness, DVR-valuative uniqueness, and
DVR-valuative uniqueness for the canonical residue-field maps at generic points of irreducible
components of `X`. -/

