/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.ProjectiveDimension.Surjective

/-!
# Lemma 15.103.4

@stack 0929
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 15.103.4 (0929): for a Noetherian local ring `R`, an ideal `I`, and a nonzero finite
`R ⧸ I`-module `E`, finite projective dimensions satisfy
`pd_R(E) = pd_R(R ⧸ I) + pd_(R ⧸ I)(E)`.  The reusable owner is phrased through the canonical
surjective local algebra map and restriction-of-scalars functor. -/

