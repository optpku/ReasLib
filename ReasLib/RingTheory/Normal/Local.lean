/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Normal.Ring
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Normal Local Rings

For a local commutative ring, the localization-based normality owner is equivalent to the familiar
domain and integrally-closed conditions.  The local-domain consequence is registered as an
instance so downstream localization arguments do not rebuild it with `letI`.
-/

@[expose] public section

universe u

variable {R : Type u} [CommRing R]

namespace IsNormalRing

end IsNormalRing

