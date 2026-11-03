/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Leray
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Leray
import StacksCheckRecall

@[expose] public section

/-!
# Leray spectral sequence

The canonical owner is the ringed-site specialization of the Grothendieck spectral sequence.
For a morphism of ringed spaces, specialize it along `opensRingedSiteHom`; no chapter-local
filtered complex or choice of comparison maps is needed.
-/

/- Lemma 20.13.4 (Leray spectral sequence): every bounded-below derived module admits a bounded,
convergent realization with second page `H^p(Y, R^q f_* K)` and abutment
`H^(p + q)(X, K)`. -/

/- The page-two target and its textbook cohomology presentation are separate reusable views. -/

/- The canonical abutment and its comparison with source global cohomology. -/

/- Realizations expose association, boundedness, finite filtrations, and convergence directly. -/

/- Functoriality is part of the shared API rather than an implicit choice in the existence proof. -/

/- Ringed spaces enter the generic owner through their canonical opens ringed site. -/

