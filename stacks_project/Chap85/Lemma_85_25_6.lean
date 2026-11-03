/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Topology.Category.LCCat.ProperHypercovering.SpectralSequence

/-!
# Lemma 85.25.6

A first-quadrant spectral sequence with `E₁^{p,q} = H^q(U_p, F_p)` converging
to `H^{p+q}(X, F)`, for a proper hypercovering in `LCCat`.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open CategoryTheory.SimplicialObject
open scoped Simplicial

noncomputable section

universe u v

/- Lemma 85.25.6. A proper hypercovering has a canonical spectral sequence
with first page `H^q(U_p, F_p)` converging to `H^{p+q}(X, F)`. -/

