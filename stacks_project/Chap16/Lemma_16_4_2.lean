/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Smooth.NeronBlowup.Localization
public import ReasLib.RingTheory.Smooth.NeronBlowup.Source

@[expose] public section

/- Lemma 16.4.2 (1): affine Neron blowups commute with localization away from the closed
center. -/

/- Lemma 16.4.2 (2): for a surjective flat finite-type source presentation, quotienting the
base-changed source chart by uniformizer-power torsion gives the affine Neron blowup. -/

/- The source-facing map lands directly in the affine Neron blowup; no codomain cast is exposed. -/

/- The reusable 0BIP core separates base-change surjectivity, kernel, and quotient properties. -/

/- The Neron specialization is a thin namespace layer over the generic chart API. -/

