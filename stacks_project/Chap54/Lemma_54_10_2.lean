/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.ArcRegularity

@[expose] public section

open AlgebraicGeometry

universe u

-- Local instance justification (search instability): `Localization.AtPrime (RingHom.ker f)` needs the canonical primality theorem, which mathlib does not register globally.
attribute [local instance] RingHom.ker_isPrime

/- Lemma 54.10.2: for a surjection from a two-dimensional Noetherian local domain onto a
complete discrete valuation ring, a point in the associated sequence of blowups eventually lies
in the regular locus, provided the localization at the kernel is a regular local ring. -/

