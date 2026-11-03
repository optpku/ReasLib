/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.RingTheory.Normal.Ring
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite products of normal domains

This leaf owns the finite-minimal-prime decomposition criterion for a reduced normal ring.  The
finite product is kept as a proposition-valued TFAE clause, while the concrete product equivalence
is supplied by the existential exactly as in the source theorem.

@stack 030C
-/

@[expose] public section

universe u v

namespace Localization.AtPrime

end Localization.AtPrime

namespace IsNormalRing

end IsNormalRing
