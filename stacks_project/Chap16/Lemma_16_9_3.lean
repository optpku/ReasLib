/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Smooth.Resolution.Localization

@[expose] public section

universe u v w

/- Lemma 16.9.3: a resolution of the base-localized map at a minimal prime
descends to a finitely presented factorization whose singular ideal avoids
the original prime.  Minimality belongs to the source setup; the descent
owner is valid for every target prime. -/

#check @AlgHom.Factorisation.Finite.Avoids
#check @AlgHom.Factorisation.Finite.Avoids.of

#check @AlgHom.Factorisation.Finite.SmoothAt
#check @AlgHom.Factorisation.Finite.SmoothAt.of

